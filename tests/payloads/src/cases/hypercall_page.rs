// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hypercall page, the enlightenments' fast path 0, and the remote TLB flush, fast path 1, which
//! needs it (docs/abi.md, "Enlightenment fast paths"; `hyperv-enlightenments`): a child whose VMM
//! puts the page's two MSRs in its MSR policy has hv keep them, and one whose hypercall policy lists
//! the flush's four codes has hv serve those calls. The case builds such a child, with one VP in its
//! reset state, and checks that:
//! - SetHypercallPolicy refuses part of the flush's codes, and takes all four;
//! - the VP's writes of the guest OS ID and of the hypercall MSR, which enables the page at a
//!   guest page that the child maps writable, run in hv without an exit to the VMM, and hv writes
//!   the page in place: the CPU's hypercall instruction, a RET, the emulator's stubs, and INT3s to
//!   the page's end, which the VP reads back;
//! - the VP's reads of the two MSRs, which hv answers from the VP directory's mirror, return what
//!   it wrote;
//! - the VP's VMCALL in real mode raises #UD from hv, as the TLFS says, rather than exiting;
//! - GetVpRegisters reads the two MSRs' values as `HvRegisterGuestOsId` and `HvRegisterHypercall`;
//! - once the VP sets the hypercall MSR's lock bit, its next write raises #GP and changes nothing,
//!   while SetVpRegisters still sets the register, as a VMM that restores a child does, and the
//!   VP's next read returns the value that it set;
//! - once SetVpRegisters puts the VP in 64-bit mode, its `Ex` flushes of VP 0, the fast space form,
//!   whose VP set hv reads from XMM0 and XMM1, and the list form, whose VP set hv reads from the
//!   input page, return success, the list form with its rep completed, without an exit, and a read
//!   right after each, through a 2 MB page whose entry the VP rewrote before it, goes to the new
//!   page; a call outside the policy still exits to the VMM.
//!
//! Where hv would wrongly let an instruction through, the VP writes what AL holds to the port
//! rather than spin, so the dispatch ends and the check fails.

use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::{Access, WITHDRAW_MAX_REPS};
use hv_abi::message::{IoPortIntercept, MessageType};
use hv_abi::policy::FAST_PATHS;
use hv_abi::register::RegisterName;
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::tlfs;
use hv_abi::vp::DispatchOutcome;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{catch, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's control block, XSAVE area, and CPUID table.
static POOL: Frames<POOL_PAGES> = Frames::new();
const POOL_PAGES: usize = 32;

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// low page, its reset page, the page where the child enables its hypercall page, and its 64-bit
/// pages: its page tables, its code, its flush's input, and the two pages that a 2 MB page of its
/// maps first and last.
struct Shared(UnsafeCell<[Page; 12]>);

// SAFETY: only the BSP's cases use the pages, one call at a time.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 12]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const LOW: usize = 2;
const RESET: usize = 3;
const HYPERCALL: usize = 4;
const PML4: usize = 5;
const PDPT: usize = 6;
const PD: usize = 7;
const LONG: usize = 8;
const INPUT: usize = 9;
const OLD: usize = 10;
const NEW: usize = 11;

/// The guest pages of the low page, which holds the real-mode IVT, the handlers, the lock's and the
/// read's code, and the stack, of the reset page, which holds the code, and of the hypercall page.
const LOW_PAGE: u64 = 0;
const RESET_PAGE: u64 = 0xf_ffff;
const HYPERCALL_PAGE: u64 = 2;
/// The 64-bit guest pages: the page tables, which map the first 2 MB to themselves and the next
/// 2 MB to [`OLD_PAGE`]'s, then the code and the input, and the 2 MB pages' first pages.
const PML4_PAGE: u64 = 3;
const PDPT_PAGE: u64 = 4;
const PD_PAGE: u64 = 5;
const LONG_PAGE: u64 = 6;
const INPUT_PAGE: u64 = 7;
const OLD_PAGE: u64 = 0x200;
const NEW_PAGE: u64 = 0x400;
/// Each guest page that the child maps, with its page of [`SHARED`].
const PAGES: [(u64, usize); 10] = [
    (LOW_PAGE, LOW),
    (RESET_PAGE, RESET),
    (HYPERCALL_PAGE, HYPERCALL),
    (PML4_PAGE, PML4),
    (PDPT_PAGE, PDPT),
    (PD_PAGE, PD),
    (LONG_PAGE, LONG),
    (INPUT_PAGE, INPUT),
    (OLD_PAGE, OLD),
    (NEW_PAGE, NEW),
];
/// The page tables' entries: present and writable, and a 2 MB page's, with PS too.
const TABLE: u64 = 0x3;
const LARGE: u64 = 0x83;
/// What [`OLD`] and [`NEW`] start with.
const OLD_MARK: u64 = 0x0001_d01d;
const NEW_MARK: u64 = 0x000e_0e0e;
/// The 64-bit VP's CR0 (PE, ET, NE, and PG), CR4 (PAE, and OSFXSR for the MOVQ that sets XMM0),
/// EFER (LME and LMA), and CS: a 64-bit code segment of selector 8, base 0, and limit 4 GB.
const LONG_CR0: u64 = 0x8000_0031;
const LONG_CR4: u64 = 0x220;
const LONG_EFER: u64 = 0x500;
const LONG_CS: u64 = 0xffff_ffff | 8 << 32 | 0xa09b << 48;
/// CPUID.80000001H:EDX.LM, which the VP's table reports so that its EFER may set LME and LMA.
const LONG_MODE: u32 = 1 << 29;
/// The 64-bit code at [`LONG_PAGE`], whose calls and reads run before any exit to the VMM, so
/// that a translation that a read caches stays cached until a flush drops it:
/// - `mov rsi, [200000h]`, a read through the 2 MB page at [`OLD_PAGE`];
/// - `mov qword [5008h], 400083h`, which moves that 2 MB page to [`NEW_PAGE`];
/// - `mov eax, 1; movq xmm0, rax; pslldq xmm0, 8; movq xmm1, rax; mov ecx, 30013h; xor edx, edx;
///   xor r8d, r8d; vmcall`, the fast HvCallFlushVirtualAddressSpaceEx with no flags, whose sparse
///   VP set, in XMM0 and XMM1, names VP 0, the caller, in its one bank, which a set of zeros
///   doesn't match;
/// - `mov rbx, [200000h]`, the read again;
/// - `mov qword [5008h], 200083h; mov rdi, rax`, which moves the page back to [`OLD_PAGE`];
/// - `mov rcx, 1_0002_0014h; mov edx, 7000h; xor r8d, r8d; vmcall`,
///   HvCallFlushVirtualAddressListEx of one rep from the input page, [`LIST_INPUT`];
/// - `mov rdx, [200000h]`, the read again;
/// - `mov rcx, rax`, then `out E9h, eax` of RSI, RDI, RBX, RCX's low and high halves, and RDX;
/// - `mov ecx, 10008h; vmcall; jmp $`, HvCallNotifyLongSpinWait, which no policy lists.
const LONG_CODE: (usize, [u8; 149]) = (
    0,
    [
        0x48, 0x8b, 0x34, 0x25, 0x00, 0x00, 0x20, 0x00, // mov rsi, [200000h]
        0x48, 0xc7, 0x04, 0x25, 0x08, 0x50, 0x00, 0x00, 0x83, 0x00, 0x40,
        0x00, // mov [5008h], 400083h
        0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
        0x66, 0x48, 0x0f, 0x6e, 0xc0, // movq xmm0, rax
        0x66, 0x0f, 0x73, 0xf8, 0x08, // pslldq xmm0, 8
        0x66, 0x48, 0x0f, 0x6e, 0xc8, // movq xmm1, rax
        0xb9, 0x13, 0x00, 0x03, 0x00, // mov ecx, 30013h
        0x31, 0xd2, // xor edx, edx
        0x45, 0x31, 0xc0, // xor r8d, r8d
        0x0f, 0x01, 0xc1, // vmcall
        0x48, 0x8b, 0x1c, 0x25, 0x00, 0x00, 0x20, 0x00, // mov rbx, [200000h]
        0x48, 0xc7, 0x04, 0x25, 0x08, 0x50, 0x00, 0x00, 0x83, 0x00, 0x20,
        0x00, // mov [5008h], 200083h
        0x48, 0x89, 0xc7, // mov rdi, rax
        0x48, 0xb9, 0x14, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00, 0x00, // mov rcx, 1_0002_0014h
        0xba, 0x00, 0x70, 0x00, 0x00, // mov edx, 7000h
        0x45, 0x31, 0xc0, // xor r8d, r8d
        0x0f, 0x01, 0xc1, // vmcall
        0x48, 0x8b, 0x14, 0x25, 0x00, 0x00, 0x20, 0x00, // mov rdx, [200000h]
        0x48, 0x89, 0xc1, // mov rcx, rax
        0x48, 0x89, 0xf0, // mov rax, rsi
        0xe7, 0xe9, // out e9h, eax
        0x48, 0x89, 0xf8, // mov rax, rdi
        0xe7, 0xe9, // out e9h, eax
        0x48, 0x89, 0xd8, // mov rax, rbx
        0xe7, 0xe9, // out e9h, eax
        0x48, 0x89, 0xc8, // mov rax, rcx
        0xe7, 0xe9, // out e9h, eax
        0x48, 0xc1, 0xe8, 0x20, // shr rax, 32
        0xe7, 0xe9, // out e9h, eax
        0x48, 0x89, 0xd0, // mov rax, rdx
        0xe7, 0xe9, // out e9h, eax
        0xb9, 0x08, 0x00, 0x01, 0x00, // mov ecx, 10008h
        0x0f, 0x01, 0xc1, // vmcall
        0xeb, 0xfe, // jmp $
    ],
);
/// The places of the 64-bit code's hypercall instructions' last bytes.
const LONG_HYPERCALLS: [usize; 3] = [52, 96, 146];
/// The list flush's input: address space 0, no flags, a sparse VP set of one bank that names VP 0,
/// which input of zeros doesn't match, and one range, the 2 MB page's first 4 KB.
const LIST_INPUT: [u64; 6] = [0, 0, tlfs::SPARSE_4K, 1, 1, OLD_PAGE << 12];

/// The guest OS ID that the VP writes, and the hypercall MSR's values: the page enabled at
/// [`HYPERCALL_PAGE`], then locked too.
const GUEST_OS_ID: u64 = 0x8100_0000_1234_5678;
const ENABLED: u64 = HYPERCALL_PAGE << 12 | 1;
const LOCKED: u64 = ENABLED | 1 << 1;

/// The code at F000:F000:
/// - `mov ecx, 40000000h; mov eax, 12345678h; mov edx, 81000000h; wrmsr`, the guest OS ID;
/// - `mov ecx, 40000001h; mov eax, 2001h; xor edx, edx; wrmsr`, the hypercall MSR, which enables
///   the page at guest page 2;
/// - `mov ax, 200h; mov ds, ax; mov eax, [0]; out E9h, eax`, the page's first four bytes;
/// - for each of the two MSRs, `mov ecx, <msr>; rdmsr; out E9h, eax; mov eax, edx; out E9h, eax`;
/// - `vmcall`, whose last byte [`HYPERCALL_LAST`] makes VMMCALL on AMD's processors, then
///   `out E9h, al; jmp $`.
const CODE: (usize, [u8; 90]) = (
    0,
    [
        0x66, 0xb9, 0x00, 0x00, 0x00, 0x40, // mov ecx, 40000000h
        0x66, 0xb8, 0x78, 0x56, 0x34, 0x12, // mov eax, 12345678h
        0x66, 0xba, 0x00, 0x00, 0x00, 0x81, // mov edx, 81000000h
        0x0f, 0x30, // wrmsr
        0x66, 0xb9, 0x01, 0x00, 0x00, 0x40, // mov ecx, 40000001h
        0x66, 0xb8, 0x01, 0x20, 0x00, 0x00, // mov eax, 2001h
        0x66, 0x31, 0xd2, // xor edx, edx
        0x0f, 0x30, // wrmsr
        0xb8, 0x00, 0x02, // mov ax, 200h
        0x8e, 0xd8, // mov ds, ax
        0x66, 0xa1, 0x00, 0x00, // mov eax, [0]
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x00, 0x00, 0x00, 0x40, // mov ecx, 40000000h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0xb9, 0x01, 0x00, 0x00, 0x40, // mov ecx, 40000001h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x0f, 0x01, 0xc1, // vmcall
        0xe6, 0xe9, // out e9h, al
        0xeb, 0xfe, // jmp $
    ],
);
/// The place of the code's hypercall instruction's last byte.
const HYPERCALL_LAST: (usize, usize) = (RESET, 85);
/// The reset vector at F000:FFF0: `jmp near F000h`.
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);
/// The IVT's #UD and #GP entries, at linear addresses 18h and 34h, which point to their handlers
/// at 0000:0500 and 0000:0510: `mov al, 06h` or `mov al, 0Dh`, then `out E9h, al; jmp $`. Every
/// other entry points to the stray handler at 0000:0520, `mov al, FFh; out E9h, al; jmp $`, so that
/// a vector that hv shouldn't raise shows rather than run the IVT's zeros as code.
const UD_ENTRY: (usize, [u8; 4]) = (0x18, [0x00, 0x05, 0x00, 0x00]);
const GP_ENTRY: (usize, [u8; 4]) = (0x34, [0x10, 0x05, 0x00, 0x00]);
const STRAY_ENTRY: [u8; 4] = [0x20, 0x05, 0x00, 0x00];
const UD_HANDLER: (usize, [u8; 6]) = (0x500, [0xb0, 0x06, 0xe6, 0xe9, 0xeb, 0xfe]);
const GP_HANDLER: (usize, [u8; 6]) = (0x510, [0xb0, 0x0d, 0xe6, 0xe9, 0xeb, 0xfe]);
const STRAY_HANDLER: (usize, [u8; 6]) = (0x520, [0xb0, 0xff, 0xe6, 0xe9, 0xeb, 0xfe]);
/// What the #UD and #GP handlers write to port E9h, and the IPs of their OUTs.
const UD_BYTE: u64 = 0x06;
const GP_BYTE: u64 = 0x0d;
const UD_OUT_IP: u64 = 0x502;
const GP_OUT_IP: u64 = 0x512;
/// The code at 0000:0600, which the VP runs with CS 0, as the handlers leave it:
/// `mov ecx, 40000001h; mov eax, 2003h; xor edx, edx; wrmsr`, which sets the lock bit, then
/// `mov eax, 2001h; wrmsr`, which the lock refuses, then `out E9h, al; jmp $`.
const LOCK_IP: u64 = 0x600;
const LOCK_CODE: (usize, [u8; 29]) = (
    0x600,
    [
        0x66, 0xb9, 0x01, 0x00, 0x00, 0x40, // mov ecx, 40000001h
        0x66, 0xb8, 0x03, 0x20, 0x00, 0x00, // mov eax, 2003h
        0x66, 0x31, 0xd2, // xor edx, edx
        0x0f, 0x30, // wrmsr
        0x66, 0xb8, 0x01, 0x20, 0x00, 0x00, // mov eax, 2001h
        0x0f, 0x30, // wrmsr
        0xe6, 0xe9, // out e9h, al
        0xeb, 0xfe, // jmp $
    ],
);
/// The code at 0000:0640: `mov ecx, 40000001h; rdmsr; out E9h, eax; mov eax, edx; out E9h, eax;
/// jmp $`, a read of the hypercall MSR.
const READ_IP: u64 = 0x640;
const READ_CODE: (usize, [u8; 19]) = (
    0x640,
    [
        0x66, 0xb9, 0x01, 0x00, 0x00, 0x40, // mov ecx, 40000001h
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xeb, 0xfe, // jmp $
    ],
);
/// The stack pointer: the low page's top. Each exception that the VP takes in real mode pushes
/// FLAGS, CS, and IP there.
const STACK: u64 = 0x1000;
/// The port that the code writes.
const PORT: u16 = 0xe9;
/// The hypercall page's MSRs, which the child's MSR policy holds.
const MSR_GUEST_OS_ID: u64 = 0x4000_0000;
const MSR_HYPERCALL: u64 = 0x4000_0001;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the hypercall page") {
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        enable(h, child);
        refused_vmcall(h, child);
        registers(h, child);
        lock(h, child);
        flush(h, child);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h),
    }
}

/// Builds the child: deposits [`POOL`], creates the child, gives it an MSR policy of the page's
/// two MSRs and a hypercall policy of the flush's codes, creates its VP 0, which may enter 64-bit
/// mode, writes and maps its pages, and finalizes it. Returns the child, if it exists, and whether
/// every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; POOL_PAGES] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    h.check(
        "DepositMemory gives hv's pool the pages for a child",
        deposited == Status::SUCCESS,
    );
    let child = hypercall::create(0);
    h.check("CreatePartition creates a child", child.is_ok());
    let Ok(child) = child else {
        return (None, false);
    };
    let input = [child, 1, MSR_GUEST_OS_ID | MSR_HYPERCALL << 32];
    // SAFETY: SetMsrPolicy writes none of the root's memory.
    let policy =
        status(unsafe { hypercall::paged(Control::simple(CallCode::SET_MSR_POLICY), input) });
    h.check(
        "SetMsrPolicy takes the hypercall page's two MSRs, fast path 0's",
        policy == Status::SUCCESS,
    );
    let codes = FAST_PATHS[1].hypercalls;
    let calls = |n: usize| {
        let words = codes[..n].iter().enumerate();
        let words = words.fold(0, |word, (k, code)| word | u64::from(code.0) << (16 * k));
        let control = Control::simple(CallCode::SET_HYPERCALL_POLICY);
        // SAFETY: SetHypercallPolicy writes none of the root's memory.
        status(unsafe { hypercall::paged(control, [child, n as u64, words]) })
    };
    let part = calls(2);
    let calls = calls(codes.len());
    h.check(
        "SetHypercallPolicy refuses part of the flush's codes, and takes all four, fast path 1's",
        part == Status::INVALID_PARAMETER && calls == Status::SUCCESS,
    );
    for vector in 0..256 {
        write(LOW, (4 * vector, STRAY_ENTRY));
    }
    write(LOW, UD_ENTRY);
    write(LOW, GP_ENTRY);
    write(LOW, UD_HANDLER);
    write(LOW, GP_HANDLER);
    write(LOW, STRAY_HANDLER);
    write(LOW, LOCK_CODE);
    write(LOW, READ_CODE);
    write(RESET, CODE);
    write(RESET, RESET_VECTOR);
    write(PML4, (0, (PDPT_PAGE << 12 | TABLE).to_le_bytes()));
    write(PDPT, (0, (PD_PAGE << 12 | TABLE).to_le_bytes()));
    write(PD, (0, LARGE.to_le_bytes()));
    write(PD, (8, (OLD_PAGE << 12 | LARGE).to_le_bytes()));
    write(LONG, LONG_CODE);
    for (k, word) in LIST_INPUT.into_iter().enumerate() {
        write(INPUT, (8 * k, word.to_le_bytes()));
    }
    write(OLD, (0, OLD_MARK.to_le_bytes()));
    write(NEW, (0, NEW_MARK.to_le_bytes()));
    if x86::vmmcall() {
        let (i, offset) = HYPERCALL_LAST;
        write(i, (offset, [tlfs::VMMCALL[2]]));
        for offset in LONG_HYPERCALLS {
            write(LONG, (offset, [tlfs::VMMCALL[2]]));
        }
    }
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only reads and
    // writes as hv's run page.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0 in its reset state, with its run page",
        created == Status::SUCCESS,
    );
    let entry = [0x8000_0001, 0, 0, u64::from(LONG_MODE)];
    // SAFETY: SetVpCpuid writes none of the root's memory.
    let cpuid = status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_VP_CPUID),
            [child, 1 << 32].into_iter().chain(entry),
        )
    });
    h.check("SetVpCpuid gives VP 0 long mode", cpuid == Status::SUCCESS);
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = PAGES
        .into_iter()
        .all(|(page, i)| map(child, page, frame(i), all) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's low page, reset page, hypercall page, and 64-bit pages",
        mapped,
    );
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && policy == Status::SUCCESS
        && calls == Status::SUCCESS
        && created == Status::SUCCESS
        && cpuid == Status::SUCCESS
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// The VP's two WRMSRs run in hv, which writes the page in place. The VP's next five OUTs write
/// the page's first four bytes, then the two MSRs as its RDMSRs read them, low half first: hv
/// answers those reads from the VP directory's mirror (DispatchVp's `page_read`).
fn enable(h: &mut Harness, child: u64) {
    let instruction = if x86::vmmcall() {
        tlfs::VMMCALL
    } else {
        tlfs::VMCALL
    };
    let code = tlfs::hypercall_code(instruction);
    let first = u64::from(u32::from_le_bytes([code[0], code[1], code[2], code[3]]));
    let read = outs::<5>(child, 3);
    h.check(
        "a VP's writes of the guest OS ID and the hypercall MSR run in hv, and the VP reads the \
         page's first bytes",
        read.is_some_and(|read| read[0] == first),
    );
    let halves = |value: u64| [value & 0xffff_ffff, value >> 32];
    h.check(
        "a VP's reads of the guest OS ID and the hypercall MSR return what it wrote",
        read.is_some_and(|read| read[1..3] == halves(GUEST_OS_ID) && read[3..] == halves(ENABLED)),
    );
    let written = (0..PAGE_SIZE).map(|k| {
        // SAFETY: the page is the case's, and hv wrote it during a dispatch, which has ended.
        unsafe { page(HYPERCALL).add(k).read_volatile() }
    });
    let expected = code
        .into_iter()
        .chain(core::iter::repeat_n(tlfs::INT3, PAGE_SIZE - code.len()));
    h.check(
        "hv writes the hypercall page in place: the hypercall instruction, RET, the stubs, and \
         INT3s",
        written.eq(expected),
    );
}

/// The VP's VMCALL in real mode, the next instruction, raises #UD from hv, whose handler writes
/// [`UD_BYTE`]: no hypercall intercept reaches the VMM. The #UD's delivery needs a stack.
fn refused_vmcall(h: &mut Harness, child: u64) {
    set_rsp(STACK);
    let outcome = dispatch(child);
    let io = port_write();
    h.check(
        "a VP's VMCALL in real mode raises #UD from hv, as the TLFS says",
        outcome == Ok(DispatchOutcome::EXIT)
            && io.is_some_and(|(rip, rax, _)| rip == UD_OUT_IP && rax & 0xff == UD_BYTE),
    );
}

/// GetVpRegisters reads the page's registers as the VP wrote the MSRs.
fn registers(h: &mut Harness, child: u64) {
    h.check(
        "GetVpRegisters reads HvRegisterGuestOsId and HvRegisterHypercall as the VP wrote them",
        register(child, RegisterName::GUEST_OS_ID) == Ok(GUEST_OS_ID)
            && register(child, RegisterName::HYPERCALL) == Ok(ENABLED),
    );
}

/// The VP sets the lock bit, and its next write raises #GP and changes nothing. A VMM's
/// SetVpRegisters still sets the register, and the VP then reads the new value.
fn lock(h: &mut Harness, child: u64) {
    set_rip(LOCK_IP);
    let outcome = dispatch(child);
    let io = port_write();
    h.check(
        "a VP's write of the hypercall MSR after it sets the lock bit raises #GP",
        outcome == Ok(DispatchOutcome::EXIT)
            && io.is_some_and(|(rip, rax, _)| rip == GP_OUT_IP && rax & 0xff == GP_BYTE),
    );
    h.check(
        "the refused write leaves the hypercall MSR locked",
        register(child, RegisterName::HYPERCALL) == Ok(LOCKED),
    );
    h.check(
        "SetVpRegisters sets HvRegisterHypercall past its lock bit",
        set_register(child, RegisterName::HYPERCALL, ENABLED) == Status::SUCCESS
            && register(child, RegisterName::HYPERCALL) == Ok(ENABLED),
    );
    set_rip(READ_IP);
    h.check(
        "a VP's read of the hypercall MSR returns the value that SetVpRegisters set",
        outs::<2>(child, 3) == Some([ENABLED, 0]),
    );
}

/// SetVpRegisters puts the VP in 64-bit mode at its code, which reads through the 2 MB page, moves
/// it, flushes VP 0 by the VP set in XMM0 and XMM1, reads it again, moves it back, flushes VP 0
/// with the list form, and reads it again: the VP's OUTs write the first read, the space form's result, the
/// second read, the list form's result, low half first, and the third read. Its last call, outside
/// the policy, exits to the VMM.
fn flush(h: &mut Harness, child: u64) {
    let long = [
        (RegisterName::CR0, LONG_CR0, 0),
        (RegisterName::CR3, PML4_PAGE << 12, 0),
        (RegisterName::CR4, LONG_CR4, 0),
        (RegisterName::EFER, LONG_EFER, 0),
        (RegisterName::CS, 0, LONG_CS),
        (RegisterName::RIP, LONG_PAGE << 12, 0),
    ];
    let header = [child, (long.len() as u64) << 32];
    let input = long
        .into_iter()
        .flat_map(|(name, low, high)| [u64::from(name.0), 0, low, high]);
    let set = Control::simple(CallCode::SET_VP_REGISTERS);
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    let set = status(unsafe { hypercall::paged(set, header.into_iter().chain(input)) });
    h.check(
        "SetVpRegisters puts the VP in 64-bit mode",
        set == Status::SUCCESS,
    );
    let read = outs::<6>(child, 2);
    h.check(
        "a VP's fast HvCallFlushVirtualAddressSpaceEx of the VP that XMM0 and XMM1 name returns \
         success without an exit",
        read.is_some_and(|read| read[1] == 0),
    );
    h.check(
        "right after that flush, the VP's read through its moved 2 MB page reaches the new page",
        read.is_some_and(|read| read[0] == OLD_MARK && read[2] == NEW_MARK),
    );
    h.check(
        "a VP's HvCallFlushVirtualAddressListEx of the VP that its input page names completes its \
         rep without an exit",
        read.is_some_and(|read| read[3] == 0 && read[4] == 1),
    );
    h.check(
        "right after that flush, the VP's read through its 2 MB page, moved back, reaches the old \
         page",
        read.is_some_and(|read| read[5] == OLD_MARK),
    );
    let outcome = dispatch(child);
    h.check(
        "a VP's call that its hypercall policy doesn't list still exits to the VMM",
        outcome == Ok(DispatchOutcome::EXIT)
            && control().message.header.kind == MessageType::HYPERCALL_INTERCEPT,
    );
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the idle VP", deleted == Status::SUCCESS);
    let unmapped = PAGES
        .into_iter()
        .all(|(page, _)| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    withdraw(h);
}

/// Withdraws the pool's pages, which must be exactly the case's.
fn withdraw(h: &mut Harness) {
    let (status, withdrawn, exact) = withdraw_all();
    h.check(
        format_args!(
            "WithdrawMemory gives back exactly the pages that the case deposited ({withdrawn} of \
             {POOL_PAGES}, then {status:?})"
        ),
        status == Status::NO_RESOURCES && exact,
    );
}

/// Withdraws hv's pool until it's empty: the status that ended it, NO_RESOURCES unless a call
/// failed otherwise, how many pages came back, and whether they're exactly [`POOL`]'s pages, each
/// once, as the isolation case checks its own.
fn withdraw_all() -> (Status, usize, bool) {
    let mut back = [false; POOL_PAGES];
    let mut exact = true;
    let mut withdrawn = 0;
    for _ in 0..=POOL_PAGES / usize::from(WITHDRAW_MAX_REPS) + 1 {
        let (status, reps) = hypercall::withdraw(WITHDRAW_MAX_REPS);
        for i in 0..usize::from(reps) {
            let frame = hypercall::output(i);
            match (0..POOL_PAGES).find(|&k| POOL.frame(k) == frame) {
                Some(k) if !back[k] => back[k] = true,
                _ => exact = false,
            }
        }
        withdrawn += usize::from(reps);
        if status != Status::SUCCESS {
            return (status, withdrawn, exact && back.iter().all(|&back| back));
        }
    }
    (Status::SUCCESS, withdrawn, false)
}

/// The values that the VP writes to [`PORT`] with its next `N` OUTs, each `len` bytes long,
/// which the VMM completes, or `None` if a dispatch ends otherwise.
fn outs<const N: usize>(child: u64, len: u64) -> Option<[u64; N]> {
    let mut values = [0; N];
    for value in &mut values {
        if dispatch(child) != Ok(DispatchOutcome::EXIT) {
            return None;
        }
        let (rip, rax, wrote) = port_write()?;
        // In real mode, only the code's `out e9h, eax` has three bytes. A handler's or a
        // fallback's two-byte `out e9h, al` means that something faulted or got through, and
        // completing it would leave the VP spinning for the next dispatch.
        if wrote != len {
            return None;
        }
        *value = rax & 0xffff_ffff;
        set_rip(rip + len);
    }
    Some(values)
}

/// The last dispatch's exit, if it's a write to [`PORT`]: the OUT's IP, RAX, and length.
fn port_write() -> Option<(u64, u64, u64)> {
    let message = control().message;
    // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    (message.header.kind == MessageType::X64_IO_PORT_INTERCEPT && io.port == PORT).then_some((
        io.header.rip,
        io.rax,
        u64::from(io.header.instruction_length_and_cr8 & 0xf),
    ))
}

/// Register `name` of VP 0 of `child`, through GetVpRegisters.
fn register(child: u64, name: RegisterName) -> Result<u64, Status> {
    let input = [child, 1 << 32, u64::from(name.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// Sets register `name` of VP 0 of `child` to `value`, through SetVpRegisters.
fn set_register(child: u64, name: RegisterName, value: u64) -> Status {
    let input = [child, 1 << 32, u64::from(name.0), 0, value, 0];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page and, for
    // the hypercall register, the hypercall page, which the case gave the child.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_REGISTERS), input) })
}

/// DispatchVp of VP 0 of `child`: its outcome, or the status that it failed with.
fn dispatch(child: u64) -> Result<DispatchOutcome, Status> {
    match fast(CallCode::DISPATCH_VP, child, 0) {
        Ok(regs) if regs.result.status() == Status::SUCCESS => Ok(DispatchOutcome(regs.rdx)),
        regs => Err(status(regs)),
    }
}

/// The fast call `code` with `rdx` and `r8`.
fn fast(code: CallCode, rdx: u64, r8: u64) -> Result<Regs, catch::Exception> {
    // SAFETY: the fast VP and partition calls touch only the run page, which the case shares with
    // hv as its run page.
    unsafe { hypercall::call(Control::fast(code), rdx, r8) }
}

/// A call's status.
fn status(regs: Result<Regs, catch::Exception>) -> Status {
    hypercall::outcome(regs).0
}

/// MapGpaPages of root frame `frame` at guest page `page` of `child`, with rights `rights`.
fn map(child: u64, page: u64, frame: u64, rights: u64) -> Status {
    let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: the case gives the child its own pages, which it writes only before it maps
    // them.
    status(unsafe { hypercall::paged(control, [child, page, rights, frame]) })
}

/// UnmapGpaPages of guest page `page` of `child`.
fn unmap(child: u64, page: u64) -> Status {
    let Some(control) = Control::rep(CallCode::UNMAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: UnmapGpaPages touches none of the root's memory.
    status(unsafe { hypercall::paged(control, [child, page, 0]) })
}

/// Page `i` of [`SHARED`].
fn page(i: usize) -> *mut u8 {
    SHARED.0.get().cast::<Page>().wrapping_add(i).cast()
}

/// The frame number of page `i` of [`SHARED`].
fn frame(i: usize) -> u64 {
    hypercall::physical(page(i)) >> 12
}

/// Writes `bytes` at `offset` in page `i` of [`SHARED`].
fn write<const N: usize>(i: usize, (offset, bytes): (usize, [u8; N])) {
    assert!(offset + N <= PAGE_SIZE);
    for (k, byte) in bytes.into_iter().enumerate() {
        // SAFETY: the page is the case's, and the child doesn't run yet.
        unsafe { page(i).add(offset + k).write_volatile(byte) };
    }
}

/// The run page's control page, as hv left it.
fn control() -> ControlPage {
    // SAFETY: the page is the VP's control page, which hv writes only while a dispatch runs.
    unsafe { page(CONTROL).cast::<ControlPage>().read_volatile() }
}

/// Sets the VP's RIP through its register page, as a VMM that completes an instruction does.
fn set_rip(rip: u64) {
    let registers = page(REGISTERS).cast::<RegisterPage>();
    // SAFETY: the register page is the VP's, which hv rewrote when the last dispatch ended, and no
    // dispatch runs now.
    unsafe {
        (&raw mut (*registers).rip).write_volatile(rip);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
    }
}

/// Sets the VP's RSP through its register page, the other general registers as they are.
fn set_rsp(rsp: u64) {
    let registers = page(REGISTERS).cast::<RegisterPage>();
    // SAFETY: as in `set_rip`.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = rsp;
        (&raw mut (*registers).gp).write_volatile(gp);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(dirty | RegisterPage::DIRTY_GENERAL_PURPOSE);
    }
}
