// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exception stubs and handler. Every exception is fatal in hv, with two exceptions. A #GP at
//! an instruction that hv's fixup table lists (`.hv_fixup`, which `hv_intrinsics::msr::try_write`
//! and `try_read` add their WRMSR and RDMSR to) resumes at the address that the table gives for it.
//! A general-detect #DB at a MOV to or from a debug register in hv's code resumes at that MOV
//! (`general_detect`): under SVM, a guest's DR7.GD survives #VMEXIT, so hv's first access of a
//! debug register after the exit raises it, before the access runs. Otherwise the handler logs a
//! diagnostic and stops hv. That includes #SX, which an INIT raises on a CPU with SVM enabled,
//! whether it reached hv or a guest (`hv_svm::cpu::enable` sets VM_CR.R_INIT). NMIs aren't
//! exceptions in this sense: vector 2's entry is the NMI handler, which returns (`nmi`).
//!
//! Each vector's stub pushes an error code of 0 unless the processor pushed one, then the vector,
//! and jumps to a common stub that saves the general-purpose registers and calls the handler
//! with the frame that they form. If the handler returns, the stub restores the registers from
//! the frame and returns from the exception. Before it calls the handler, the stub waits if an access
//! to the SMI command port holds the CPU, or is the CPU's to make: until that's over, the firmware's
//! SMI handler may change the CPU's registers (`smi`).

use core::arch::global_asm;
use core::fmt;
use core::ptr;
use core::slice;
use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering, compiler_fence};

use hv_abi::boot::PAGE_SIZE;
use hv_intrinsics::{cr, dr, hardware};
use hv_paging::format::{Entry, Format};
use hv_paging::table::index;
use hv_paging::x64::X64;

use crate::log::error;
use crate::percpu::{self, MAX_CPUS};
use crate::{gdt, mce, memory, stop};

/// The exception vectors.
pub const VECTORS: usize = 32;
const DEBUG: u64 = 1;
const DOUBLE_FAULT: u64 = 8;
const GENERAL_PROTECTION: u64 = 13;
const PAGE_FAULT: u64 = 14;
const MACHINE_CHECK: u64 = 18;
/// AMD's security exception (#SX), and its error code for an INIT that VM_CR.R_INIT redirected
/// (APM Vol. 2 §15.28).
const SECURITY: u64 = 30;
const SECURITY_INIT: u64 = 1;

/// The vectors' mnemonics (SDM Vol. 3A §7.15; #HV, #VC, and #SX are AMD's).
const NAMES: [&str; VECTORS] = [
    "#DE", "#DB", "NMI", "#BP", "#OF", "#BR", "#UD", "#NM", "#DF", "reserved", "#TS", "#NP", "#SS",
    "#GP", "#PF", "reserved", "#MF", "#AC", "#MC", "#XM", "#VE", "#CP", "reserved", "reserved",
    "reserved", "reserved", "reserved", "reserved", "#HV", "#VC", "#SX", "reserved",
];

/// The registers at the exception: the ones that the stubs save, then the frame that the
/// processor pushed.
#[repr(C)]
struct Frame {
    r15: u64,
    r14: u64,
    r13: u64,
    r12: u64,
    r11: u64,
    r10: u64,
    r9: u64,
    r8: u64,
    rbp: u64,
    rdi: u64,
    rsi: u64,
    rdx: u64,
    rcx: u64,
    rbx: u64,
    rax: u64,
    vector: u64,
    error_code: u64,
    rip: u64,
    cs: u64,
    rflags: u64,
    rsp: u64,
    ss: u64,
}

global_asm!(
    ".macro exception_stub vector, error_code",
    ".balign 16",
    "exception_stub_\\vector:",
    ".if \\error_code == 0",
    "push 0",
    ".endif",
    "push \\vector",
    "jmp exception_common",
    ".endm",
    // The processor pushes an error code for #DF, #TS, #NP, #SS, #GP, #PF, #AC, #CP, #VC, and #SX.
    ".irp vector, 0,1,3,4,5,6,7,9,15,16,18,19,20,22,23,24,25,26,27,28,31",
    "exception_stub \\vector, 0",
    ".endr",
    ".irp vector, 8,10,11,12,13,14,17,21,29,30",
    "exception_stub \\vector, 1",
    ".endr",
    // The common stub saves the general-purpose registers, waits if an access to the SMI command port
    // holds the CPU, or is the CPU's to make (`hv_smi_exception`), and calls `handle` with the frame.
    // The processor aligned the stack to 16 bytes before it pushed its frame, so with the error code,
    // the vector, and the registers, 22 quadwords in all, it's aligned again at the call. If `handle`
    // returns, the stub restores the registers, drops the vector and the error code, and returns to
    // the frame's RIP.
    "exception_common:",
    ".irp register, rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15",
    "push \\register",
    ".endr",
    "call hv_smi_exception",
    "mov rdi, rsp",
    "cld",
    "call {handle}",
    ".irp register, r15,r14,r13,r12,r11,r10,r9,r8,rbp,rdi,rsi,rdx,rcx,rbx,rax",
    "pop \\register",
    ".endr",
    "add rsp, 16",
    "iretq",
    ".pushsection .rodata.hv_exception_stubs, \"a\"",
    ".balign 8",
    ".global hv_exception_stubs",
    "hv_exception_stubs:",
    ".quad exception_stub_0, exception_stub_1, hv_nmi_entry",
    ".irp vector, 3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
    ".quad exception_stub_\\vector",
    ".endr",
    ".popsection",
    handle = sym handle,
);

unsafe extern "C" {
    /// The address of each vector's entry.
    static hv_exception_stubs: [u64; VECTORS];
    /// The fixup table, from the linker script: pairs of the address of an instruction whose #GP
    /// hv recovers from and the address where hv then resumes.
    static __hv_fixup_start: [u64; 2];
    static __hv_fixup_end: [u64; 2];
    /// hv's code, from the linker script: from its start up to its read-only data.
    static __hv_start: u8;
    static __rodata_start: u8;
}

/// DR6's BD (bit 13): the #DB is a general-detect fault, an access of a debug register while DR7.GD
/// was set (APM Vol. 2 §13.1.3.5).
const DR6_BD: u64 = 1 << 13;

/// DR6's value at reset, on AMD's processors and Intel's, which the handler leaves after a
/// general-detect #DB.
const DR6_RESET: u64 = 0xffff_0ff0;

/// The address of the MOV at which the handler last resumed a general-detect #DB, so that the
/// test-db hook can tell which of its MOVs took it.
#[cfg(feature = "test-db")]
pub static RESUMED_AT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The address of each vector's entry: its stub, or for NMIs, the NMI handler's.
pub fn stubs() -> [u64; VECTORS] {
    // SAFETY: the assembly above defines the table, which nothing writes.
    unsafe { hv_exception_stubs }
}

/// Resumes after a #GP that hv recovers from, at the address that the fixup table gives for the
/// faulting instruction, and after a general-detect #DB at hv's MOV of a debug register, at that
/// MOV; stops hv at any other exception.
extern "C" fn handle(frame: &mut Frame) {
    #[cfg(feature = "test-smi-stop")]
    crate::hooks::check_access();
    if general_detect(frame) {
        #[cfg(feature = "test-db")]
        RESUMED_AT.store(frame.rip, core::sync::atomic::Ordering::Relaxed);
        // Delivering the #DB cleared DR7.GD, so this write and the resumed MOV complete. The next
        // VMRUN loads the guest's own DR6 from its VMCB.
        hardware::write_dr6(DR6_RESET);
        return;
    }
    match fixup(frame) {
        Some(resume) => frame.rip = resume,
        None => {
            let index = percpu::current().index as usize;
            let outer = DUMPING[index].load(Ordering::Relaxed);
            if !outer.is_null() {
                let cr2 = DUMPING_CR2[index].load(Ordering::Relaxed);
                // SAFETY: a fault while this CPU read the bytes at RIP for an earlier exception
                // (`dump`), whose frame stays where that exception pushed it, since its handler
                // never resumes: hv stops for that exception, without those bytes. That exception
                // used no IST stack (hv reads none for a #DF or an #MC, which do), and this one
                // pushed its frame below that one's, or on its own IST stack.
                let outer = unsafe { &*outer };
                let cut = Dump::Cut {
                    vector: frame.vector,
                    rip: frame.rip,
                };
                stop::fatal(|| report(outer, cr2, cut))
            }
            // A fault while reporting would overwrite CR2, so it's read first.
            let cr2 = cr::read_cr2();
            DUMPING_CR2[index].store(cr2, Ordering::Relaxed);
            // A machine check may come from the bytes at RIP, or from hv's tables, and another one
            // while it's in progress shuts the processor down; a double fault's saved RIP is
            // undefined (SDM Vol. 3A §7.15). So for those, hv reads neither.
            let first = match frame.vector {
                MACHINE_CHECK => Dump::Skipped("for a machine check, which they may have raised"),
                DOUBLE_FAULT => Dump::Skipped("for a double fault, whose saved RIP is undefined"),
                _ => Dump::Taken(dump(frame, frame.rip)),
            };
            stop::fatal(|| report(frame, cr2, first))
        }
    }
}

/// Each CPU's exception whose bytes at RIP its handler reads (`dump`), while it reads them: an
/// exception that comes meanwhile, such as a fault of those reads, which a wrong read of hv's own
/// tables could cause, skips them and goes straight to the stop. hv then stops for the earlier
/// exception and reports it, with its CR2 (`DUMPING_CR2`), without the bytes; a fault of the
/// report's own read, which follows the first read's lines, ends the run without a second report
/// (`stop::fatal`), since this CPU reports already.
static DUMPING: [AtomicPtr<Frame>; MAX_CPUS] =
    [const { AtomicPtr::new(ptr::null_mut()) }; MAX_CPUS];

/// Each CPU's CR2 at the exception whose bytes its handler reads (`DUMPING`).
static DUMPING_CR2: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

/// The bytes at `va` for the exception of `frame` (`Code::read`), with this CPU's mark set
/// meanwhile (`DUMPING`). The fences keep `DUMPING_CR2`'s store ahead of the mark, the mark ahead
/// of the reads, and the clear after them, in program order for this CPU's own handler, which is
/// all that reads them.
fn dump(frame: &Frame, va: u64) -> Code {
    let slot = &DUMPING[percpu::current().index as usize];
    compiler_fence(Ordering::SeqCst);
    slot.store(ptr::from_ref(frame).cast_mut(), Ordering::Relaxed);
    compiler_fence(Ordering::SeqCst);
    let code = Code::read(va);
    compiler_fence(Ordering::SeqCst);
    slot.store(ptr::null_mut(), Ordering::Relaxed);
    code
}

/// What the report says of the bytes at RIP as the exception was taken: what hv read; that the
/// exception with this vector, at this RIP, cut the read short; or that hv read none, and why.
#[derive(Clone, Copy)]
enum Dump {
    Taken(Code),
    Cut { vector: u64, rip: u64 },
    Skipped(&'static str),
}

/// Where hv's page tables map an address of hv's (`walk`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mapping {
    /// To this physical address, in a page whose entry is at `level` (1 for a 4 KiB page).
    Page { pa: u64, level: u64 },
    /// Nowhere: the entry at `level` is absent.
    Absent { level: u64, entry: u64 },
    /// Past the walk's reach: the table at `level` lies outside the boot pool.
    Outside { level: u64, table: u64 },
}

/// hv's walk of its own page tables for `va`: hv-paging's verified index and decode of each entry
/// (`table::index`, `X64::decode`), whose table it reads through `memory::virt` only where the
/// table's frame lies in the boot pool, which hv takes its tables from, and which `memory::virt`
/// reaches whether the CPU runs on the entry tables or on hv's own.
fn walk(va: u64) -> Mapping {
    let (first, past) = memory::pool_span();
    let mut table = cr::read_cr3() & 0x000f_ffff_ffff_f000;
    let mut level: u64 = if cr::read_cr4() & (1 << 12) != 0 {
        5
    } else {
        4
    };
    loop {
        let frame = table / PAGE_SIZE;
        if frame < first || frame >= past {
            return Mapping::Outside { level, table };
        }
        // SAFETY: the table lies in the boot pool, RAM that `memory::virt` reaches on the entry
        // tables, at its identity address, and on hv's own, in the direct map, and the entry is one
        // of its 512 8-byte entries.
        let entry = unsafe {
            memory::virt(table + index(va, level) * 8)
                .cast::<u64>()
                .read_volatile()
        };
        match X64::decode(entry, level) {
            Entry::Absent => return Mapping::Absent { level, entry },
            Entry::Page { addr, .. } => {
                let span = PAGE_SIZE << (9 * (level - 1));
                return Mapping::Page {
                    pa: addr | (va & (span - 1)),
                    level,
                };
            }
            Entry::Table { addr } => {
                table = addr;
                level -= 1;
            }
        }
    }
}

/// The bytes at an address of hv's, as hv's report reads them: where hv's tables map the address
/// (`walk`), up to 16 bytes, read through hv's own mapping, as far as the tables map them.
#[derive(Clone, Copy)]
struct Code {
    at: Mapping,
    bytes: [u8; 16],
    len: usize,
}

impl Code {
    fn read(va: u64) -> Code {
        let at = walk(va);
        let mut code = Code {
            at,
            bytes: [0; 16],
            len: 0,
        };
        if !matches!(at, Mapping::Page { .. }) {
            return code;
        }
        for (i, byte) in code.bytes.iter_mut().enumerate() {
            let a = va.wrapping_add(i as u64);
            if i > 0 && a.is_multiple_of(PAGE_SIZE) && !matches!(walk(a), Mapping::Page { .. }) {
                break;
            }
            // SAFETY: hv's page tables map the byte's page, as the walk found, so the read can't
            // fault but for a wrong read of the tables, which `DUMPING` guards against.
            *byte = unsafe { (a as *const u8).read_volatile() };
            code.len += 1;
        }
        code
    }
}

/// Bytes, as `0f 0b ...`, or `none`.
pub(crate) struct Bytes<'a>(pub(crate) &'a [u8]);

impl fmt::Display for Bytes<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("none");
        }
        for (i, b) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(" ")?;
            }
            write!(f, "{b:02x}")?;
        }
        Ok(())
    }
}

/// The report's lines on the bytes at the RIP of `frame`'s exception: where hv's tables mapped RIP
/// as it took the exception, and the bytes that it read then, `first`; then, read again now, where
/// the tables map RIP, if elsewhere, and the bytes. Through the same translation, in a page that
/// nothing writes, such as hv's text, they differ where the platform below hv showed hv other bytes
/// for a moment (docs/testing.md, "Wrong reads under nested WHPX"); elsewhere, another CPU may have
/// written them, since the first read comes before hv stops the others. It logs the first read
/// before it reads again, so that a fault of the second read, which ends the run (`stop::fatal`),
/// loses nothing of the first. Where an exception cut the first read short, or hv read none for a
/// machine check or a double fault, it says so and reads no more.
fn report_code(frame: &Frame, first: Dump) {
    let rip = frame.rip;
    let taken = match first {
        Dump::Taken(code) => code,
        Dump::Cut { vector, rip: at } => {
            let name = NAMES.get(vector as usize).copied().unwrap_or("?");
            error!(
                "bytes at RIP when taken: not read, exception {vector} ({name}) at {at:#x} cut the \
                 read short"
            );
            return;
        }
        Dump::Skipped(why) => {
            error!("bytes at RIP: not read {why}");
            return;
        }
    };
    let before = &taken.bytes[..taken.len];
    report_mapping("", rip, taken.at);
    error!("bytes at RIP when taken: {}", Bytes(before));
    let now = dump(frame, rip);
    if now.at != taken.at {
        report_mapping("a moment later, ", rip, now.at);
    }
    let after = &now.bytes[..now.len];
    let same = if before == after {
        "the same"
    } else {
        "they differ"
    };
    error!("bytes at RIP a moment later: {} ({same})", Bytes(after));
}

/// The report's line on where hv's tables map RIP `rip`, `at`, after `prefix`.
fn report_mapping(prefix: &str, rip: u64, at: Mapping) {
    match at {
        Mapping::Page { pa, level } => {
            let size = match level {
                1 => "4 KiB",
                2 => "2 MiB",
                _ => "1 GiB",
            };
            error!("{prefix}RIP's physical address {pa:#x}, in a {size} page");
        }
        Mapping::Absent { level, entry } => {
            error!(
                "{prefix}RIP {rip:#x} isn't mapped: hv's page tables' entry at level {level} is \
                 {entry:#x}"
            );
        }
        Mapping::Outside { level, table } => {
            error!(
                "{prefix}the walk of RIP {rip:#x} leaves the boot pool at level {level}, table \
                 {table:#x}"
            );
        }
    }
}

/// Where hv resumes after the exception of `frame`: only a #GP in hv's own code (its code
/// selector) at an instruction that the fixup table lists exactly.
fn fixup(frame: &Frame) -> Option<u64> {
    if frame.vector != GENERAL_PROTECTION || frame.cs != u64::from(gdt::CODE_SELECTOR) {
        return None;
    }
    let start = &raw const __hv_fixup_start;
    let end = &raw const __hv_fixup_end;
    // The symbols are distinct statics, so the length comes from their addresses.
    let len = (end as usize - start as usize) / size_of::<[u64; 2]>();
    // SAFETY: the linker script places the table between the two symbols, in hv's read-only
    // data, as whole pairs of 8-byte-aligned quadwords, which nothing writes.
    let table = unsafe { slice::from_raw_parts(start, len) };
    table
        .iter()
        .find(|&&[fault, _]| fault == frame.rip)
        .map(|&[_, resume]| resume)
}

/// Whether the exception of `frame` is a general-detect #DB at a MOV to or from a debug register in
/// hv's own code (its code selector): DR6.BD set, and the bytes at RIP `0F 21` or `0F 23` after at
/// most one REX prefix, a MOV that hasn't run, since general detect is a fault. hv sets no DR7.GD
/// but in its test-db hook, and no TF or breakpoint of its own, and #VMEXIT disables every
/// breakpoint in DR7 but keeps its other bits (`hv_hwspec::svm::regs`), so such a #DB comes only
/// from a guest's GD that a #VMEXIT left in the processor: delivering it cleared GD, and the
/// guest's DR7, GD included, stays in its VMCB for its next run. DR6's other bits can't decide,
/// since they may hold the guest's sticky status bits. On VMX, a VM exit loads DR7 with 400H, which
/// clears GD.
fn general_detect(frame: &Frame) -> bool {
    if frame.vector != DEBUG || frame.cs != u64::from(gdt::CODE_SELECTOR) {
        return false;
    }
    if dr::read_dr6() & DR6_BD == 0 {
        return false;
    }
    let (start, end) = (
        &raw const __hv_start as u64,
        &raw const __rodata_start as u64,
    );
    if frame.rip < start || frame.rip.saturating_add(3) > end {
        return false;
    }
    let code = frame.rip as *const u8;
    // SAFETY: the three bytes lie in hv's code, which hv's page tables map, and which nothing
    // writes.
    let bytes = unsafe { [code.read(), code.add(1).read(), code.add(2).read()] };
    let opcode = if bytes[0] & 0xf0 == 0x40 {
        [bytes[1], bytes[2]]
    } else {
        [bytes[0], bytes[1]]
    };
    opcode == [0x0f, 0x21] || opcode == [0x0f, 0x23]
}

/// Reports the exception of `f`, with CR2 `cr2` as the exception left it, and the bytes at RIP as
/// the handler read them when it took the exception, `first`.
fn report(f: &Frame, cr2: u64, first: Dump) {
    let name = NAMES.get(f.vector as usize).copied().unwrap_or("?");
    error!(
        "exception {} ({name}), error code {:#x}, at {:#x}",
        f.vector, f.error_code, f.rip
    );
    if f.vector == PAGE_FAULT {
        error!("page-fault address {cr2:#x}");
    }
    if f.vector == SECURITY && f.error_code == SECURITY_INIT {
        error!("an INIT, which VM_CR.R_INIT turns into #SX");
    }
    error!(
        "cs {:#x}, rflags {:#x}, rsp {:#x}, ss {:#x}",
        f.cs, f.rflags, f.rsp, f.ss
    );
    let (cr0, cr3, cr4) = (cr::read_cr0(), cr::read_cr3(), cr::read_cr4());
    error!("cr0 {cr0:#x}, cr3 {cr3:#x}, cr4 {cr4:#x}");
    error!(
        "rax {:#018x} rbx {:#018x} rcx {:#018x} rdx {:#018x}",
        f.rax, f.rbx, f.rcx, f.rdx
    );
    error!(
        "rsi {:#018x} rdi {:#018x} rbp {:#018x} r8  {:#018x}",
        f.rsi, f.rdi, f.rbp, f.r8
    );
    error!(
        "r9  {:#018x} r10 {:#018x} r11 {:#018x} r12 {:#018x}",
        f.r9, f.r10, f.r11, f.r12
    );
    error!(
        "r13 {:#018x} r14 {:#018x} r15 {:#018x}",
        f.r13, f.r14, f.r15
    );
    report_code(f, first);
    // Last, since a fault while it reads them would end the report. A machine check that cut the
    // read of the bytes at RIP short is the one whose banks hold it.
    if f.vector == MACHINE_CHECK
        || matches!(
            first,
            Dump::Cut {
                vector: MACHINE_CHECK,
                ..
            }
        )
    {
        mce::report();
    }
}
