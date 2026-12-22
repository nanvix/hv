// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! L1's SVM: each CPU runs an L2 of its own, from a VMCB of its own, on L1's code, page tables, GDT
//! and IDT, through nested page tables (NPT) that every CPU shares, and that L1 builds once and
//! never changes. They map the first GiB to itself in 2 MiB pages. Each entry has its accessed bit
//! set, and a leaf its dirty bit too, so that no walk writes them.

use core::arch::x86_64::__cpuid;
use core::arch::{asm, global_asm};
use core::ptr;

use crate::MAX_CPUS;

/// L2's stack.
const L2_STACK: usize = 16 * 1024;

/// The VMCB's fields that the probe sets or reads (AMD64 APM Vol. 2, Appendix B), by offset.
const EXCEPTIONS: usize = 0x008;
const MISC1: usize = 0x00c;
const MISC2: usize = 0x010;
const IOPM_BASE: usize = 0x040;
const MSRPM_BASE: usize = 0x048;
const ASID: usize = 0x058;
const EXIT_CODE: usize = 0x070;
const EXIT_INFO1: usize = 0x078;
const EXIT_INFO2: usize = 0x080;
const NP_ENABLE: usize = 0x090;
const N_CR3: usize = 0x0b0;
const ES: usize = 0x400;
const GDTR: usize = 0x460;
const IDTR: usize = 0x480;
const EFER: usize = 0x4d0;
const CR4: usize = 0x548;
const CR3: usize = 0x550;
const CR0: usize = 0x558;
const DR7: usize = 0x560;
const DR6: usize = 0x568;
const RFLAGS: usize = 0x570;
const RIP: usize = 0x578;
const RSP: usize = 0x5d8;
const RAX: usize = 0x5f8;
const G_PAT: usize = 0x668;
/// The intercepts, so that nothing but its checks runs in L2 without L1 seeing it: every exception
/// but vectors 2 and 9, whose intercepts the processor doesn't implement, and NMIs; CPUID, INVD, HLT,
/// INVLPGA, I/O and MSR accesses (through maps that take them all), task switches and shutdown; and
/// VMRUN, VMMCALL, VMLOAD, VMSAVE, STGI, CLGI, SKINIT, ICEBP, WBINVD, MONITOR, MWAIT and XSETBV.
const INTERCEPTS: [(usize, u32); 3] = [
    (EXCEPTIONS, !(1 << 2 | 1 << 9)),
    (
        MISC1,
        1 << 1 | 1 << 18 | 1 << 22 | 1 << 24 | 1 << 26 | 1 << 27 | 1 << 28 | 1 << 29 | 1 << 31,
    ),
    (MISC2, 0x3f7f),
];
/// The exit codes of VMMCALL and of a VMRUN that refused its VMCB.
pub const EXIT_VMMCALL: u64 = 0x81;
pub const EXIT_INVALID: u64 = u64::MAX;
/// An NPT entry's flags: present, writable, user (as every NPT access is), and accessed; a 2 MiB
/// page's are also dirty and large.
const NEXT: u64 = 0x27;
const LARGE: u64 = 0xe7;

#[repr(C, align(4096))]
struct Page([u64; 512]);

const ZERO: Page = Page([0; 512]);

static mut HSAVE: [Page; MAX_CPUS] = [ZERO; MAX_CPUS];
static mut VMCBS: [Page; MAX_CPUS] = [ZERO; MAX_CPUS];
static mut IOPM: [Page; 3] = [ZERO; 3];
static mut MSRPM: [Page; 2] = [ZERO; 2];
/// The NPT: its PML4, its PDPT, and the PD of the first GiB.
static mut NPT: [Page; 3] = [ZERO; 3];

#[repr(C, align(4096))]
struct Stacks([[u8; L2_STACK]; MAX_CPUS]);

static mut L2_STACKS: Stacks = Stacks([[0; L2_STACK]; MAX_CPUS]);

/// The NPT's table `index`, by its address, which is also its GPA.
fn table(index: usize) -> u64 {
    (&raw const NPT) as u64 + 4096 * index as u64
}

/// Builds the NPT and the permission maps.
pub fn init() {
    let [pml4, pdpt, pd] = [0, 1, 2].map(|index| table(index) as *mut u64);
    // SAFETY: the NPT and the maps are L1's own, which it builds before any L2 runs; every bit set
    // in the maps makes every I/O port and MSR exit.
    unsafe {
        pml4.write(table(1) | NEXT);
        pdpt.write(table(2) | NEXT);
        for page in 0..512 {
            pd.add(page).write((page as u64) << 21 | LARGE);
        }
        ptr::write_bytes(&raw mut IOPM, 0xff, 1);
        ptr::write_bytes(&raw mut MSRPM, 0xff, 1);
    }
}

fn vmcb(cpu: usize) -> *mut u8 {
    (&raw mut VMCBS).cast::<Page>().wrapping_add(cpu).cast()
}

fn set<T: Copy>(cpu: usize, field: usize, value: T) {
    // SAFETY: `field` is one of the offsets above, a naturally aligned field of the CPU's VMCB, which
    // only that CPU uses, of type `T`.
    unsafe { vmcb(cpu).add(field).cast::<T>().write_volatile(value) };
}

fn get(cpu: usize, field: usize) -> u64 {
    // SAFETY: as in `set`.
    unsafe { vmcb(cpu).add(field).cast::<u64>().read_volatile() }
}

/// Turns SVM on, on CPU `cpu`, and readies its VMCB to run L2 from the start of `main`, in 64-bit
/// mode at CPL 0, on L1's own control registers, GDT and IDT.
pub fn ready(cpu: usize, main: extern "C" fn(usize) -> !) {
    const IA32_EFER: u32 = 0xc000_0080;
    const VM_HSAVE_PA: u32 = 0xc001_0117;
    wrmsr(IA32_EFER, rdmsr(IA32_EFER) | 1 << 12);
    wrmsr(
        VM_HSAVE_PA,
        (&raw const HSAVE).cast::<Page>().wrapping_add(cpu) as u64,
    );
    // SAFETY: the VMCB is the CPU's own page.
    unsafe { ptr::write_bytes(vmcb(cpu), 0, 4096) };
    for (field, bits) in INTERCEPTS {
        set(cpu, field, bits);
    }
    set(cpu, IOPM_BASE, (&raw const IOPM) as u64);
    set(cpu, MSRPM_BASE, (&raw const MSRPM) as u64);
    set(cpu, ASID, 1u32);
    set(cpu, NP_ENABLE, 1u64);
    set(cpu, N_CR3, table(0));
    // ES, CS, SS and DS: a selector, attributes, a limit, and a base of 0.
    let segments = [
        (0x10u16, 0xc93u16),
        (0x08, 0xa9b),
        (0x10, 0xc93),
        (0x10, 0xc93),
    ];
    for (i, (selector, attributes)) in segments.into_iter().enumerate() {
        set(cpu, ES + 16 * i, selector);
        set(cpu, ES + 16 * i + 2, attributes);
        set(cpu, ES + 16 * i + 4, u32::MAX);
    }
    let ([gdtr, idtr], [cr0, cr3, cr4]) = (descriptor_tables(), crs());
    for (field, (limit, base)) in [(GDTR, gdtr), (IDTR, idtr)] {
        set(cpu, field + 4, u32::from(limit));
        set(cpu, field + 8, base);
    }
    set(cpu, EFER, rdmsr(IA32_EFER));
    set(cpu, CR0, cr0);
    set(cpu, CR3, cr3);
    set(cpu, CR4, cr4);
    set(cpu, DR7, 0x400u64);
    set(cpu, DR6, 0xffff_0ff0u64);
    set(cpu, RFLAGS, 2u64);
    set(cpu, RIP, main as usize as u64);
    // As a CALL would leave it at `main`'s entry.
    let top = (&raw const L2_STACKS) as u64 + ((cpu + 1) * L2_STACK) as u64;
    set(cpu, RSP, top - 8);
    set(cpu, G_PAT, 0x0007_0406_0007_0406u64);
}

/// Runs CPU `cpu`'s L2 until it exits, with `cpu` in RDI, which L2's `main` takes on its first
/// entry, and returns the exit's code and information words, and L2's RIP and RAX.
pub fn enter(cpu: usize) -> [u64; 5] {
    // SAFETY: `ready` turned SVM on and readied the CPU's VMCB; VMRUN saves L1's state in its host
    // save area and restores it at the exit, and the wrapper keeps L1's callee-saved registers. STGI
    // sets GIF again, which the exit cleared.
    unsafe {
        wrr_vmrun(vmcb(cpu) as u64, cpu);
        asm!("stgi", options(nomem, nostack));
    }
    [EXIT_CODE, EXIT_INFO1, EXIT_INFO2, RIP, RAX].map(|field| get(cpu, field))
}

/// Resumes CPU `cpu`'s L2 at `rip`.
pub fn resume_at(cpu: usize, rip: u64) {
    set(cpu, RIP, rip);
}

unsafe extern "C" {
    fn wrr_vmrun(vmcb: u64, cpu: usize);
}

global_asm!(
    r#"
    .section .text
    .global wrr_vmrun
wrr_vmrun:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    mov rax, rdi
    mov rdi, rsi
    vmrun rax
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
"#
);

/// The index of the CPU whose L2 runs this, by the stack that it runs on, or none in L1.
pub fn l2_cpu() -> Option<usize> {
    let offset = crate::rsp().checked_sub((&raw const L2_STACKS) as usize)?;
    (offset < MAX_CPUS * L2_STACK).then_some(offset / L2_STACK)
}

/// Whether the CPU has SVM with nested paging (CPUID 8000_0001h ECX[2], and 8000_000Ah EDX[0]), and
/// lets L1 turn it on: VM_CR's SVMDIS, bit 4, is clear.
pub fn available() -> bool {
    const VM_CR: u32 = 0xc001_0114;
    __cpuid(0x8000_0001).ecx & 1 << 2 != 0
        && rdmsr(VM_CR) & 1 << 4 == 0
        && __cpuid(0x8000_000a).edx & 1 != 0
}

/// GDTR's and IDTR's limits and bases.
fn descriptor_tables() -> [(u16, u64); 2] {
    let mut pointers = [[0u8; 10]; 2];
    let [gdtr, idtr] = &mut pointers;
    // SAFETY: SGDT and SIDT each store 10 bytes, which each pointer holds.
    unsafe {
        asm!("sgdt [{}]", "sidt [{}]", in(reg) gdtr.as_mut_ptr(), in(reg) idtr.as_mut_ptr(),
            options(nostack));
    }
    pointers.map(|[l0, l1, base @ ..]| (u16::from_le_bytes([l0, l1]), u64::from_le_bytes(base)))
}

/// CR0, CR3 and CR4.
fn crs() -> [u64; 3] {
    let (cr0, cr3, cr4): (u64, u64, u64);
    // SAFETY: reading the control registers has no effects.
    unsafe {
        asm!("mov {}, cr0", "mov {}, cr3", "mov {}, cr4", out(reg) cr0, out(reg) cr3, out(reg) cr4,
            options(nomem, nostack, preserves_flags));
    }
    [cr0, cr3, cr4]
}

fn rdmsr(msr: u32) -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: the probe reads only MSRs that an SVM processor has.
    unsafe {
        asm!("rdmsr", in("ecx") msr, out("eax") low, out("edx") high, options(nomem, nostack))
    };
    u64::from(high) << 32 | u64::from(low)
}

fn wrmsr(msr: u32, value: u64) {
    // SAFETY: the probe writes only EFER.SVME and the host save area's address, which only SVM uses.
    unsafe {
        asm!("wrmsr", in("ecx") msr, in("eax") value as u32, in("edx") (value >> 32) as u32,
            options(nostack));
    }
}
