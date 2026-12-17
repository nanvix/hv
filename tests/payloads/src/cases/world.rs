// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch (docs/abi.md, `DispatchVp`; `world-switch`): the root runs a child's VP on its
//! own CPU. The case builds a child with one VP in its reset state, whose code at the reset vector
//! writes a byte to port E9h and then spins, and checks that:
//! - the port write ends the dispatch with an exit message for the VMM;
//! - a physical interrupt that arrives while the VP spins ends the dispatch with nothing for the
//!   VMM, and reaches the root;
//! - the VP runs with its own CR2, DR0 to DR3, and DR6, which VM transitions don't switch, never
//!   with the root's, and the root gets its own back;
//! - likewise for the MSRs that hv switches in software (STAR, LSTAR, CSTAR, FMASK,
//!   KERNEL_GS_BASE, and TSC_AUX), XCR0, and an XSAVE component (XMM0);
//! - a DispatchVp that fails takes none of the VMM's register-page fields: a dirty RFLAGS with a
//!   reserved bit set, or one that VM entry refuses in real mode, leaves every dirty field dirty
//!   and hv's copy of the registers as it was;
//! - the VP's read of a guest page that its partition doesn't map exits to the VMM with the
//!   page's address, once hv's walk of the partition's nested tables finds that the access is
//!   denied, and a write to a page that it maps read-only exits as a GPA intercept instead; under
//!   VMX, both messages give the access's guest-linear address, which translates to the GPA, while
//!   SVM's nested page faults report none, so the messages mark it invalid;
//! - a VP that single-steps through its own #DB handler, an exit for every instruction, doesn't
//!   keep the CPU from the root: hv returns it after 64 exits that it handled itself;
//! - a VP reads IA32_SPEC_CTRL natively where hv switches the MSR, and where the CPUs lack it, so
//!   that hv doesn't, the VP's read raises #GP from hv, since a child's default policy holds it;
//! - a VP's MOV to CR0 that turns paging on and clears CD and NW at once, and one that turns it off
//!   and sets them, run in hv, as on the processor;
//! - a VP's fetch from a page that its partition maps without the execute right exits to the VMM
//!   as a GPA intercept, once hv's walk of the partition's nested tables, EPT or NPT, finds that
//!   the rights deny it;
//! - the SYSCALL MSRs and KERNEL_GS_BASE that a VP writes itself stay its own: GetVpRegisters reads
//!   them back, SFMASK included, and so does the VP after its next entry; and under SVM, a VP that
//!   sets STAR's bits 31:0, which AMD's processors take as legacy mode's SYSCALL target, runs
//!   again, and SetVpRegisters sets that STAR back, while under VMX, the VP's WRMSR raises #GP,
//!   but under KVM's nested VMX (`syscall`);
//! - one VP runs on two CPUs in turn, as the VMM dispatches it on each, and goes on where it
//!   stopped on the other (`migration`);
//! - where the CPUs have protection keys, a second VP, whose CPUID table reports them, keeps its
//!   PKRU across dispatches, with XCR0[9] set and clear, no VP reads the root's PKRU or another
//!   VP's, and GetVpState and SetVpState carry the second VP's PKRU in its XSAVE state (`pkru`).

use core::arch::asm;
use core::cell::UnsafeCell;

use hv_abi::hypercall::{CallCode, CallResult, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::message::{AccessType, IoPortIntercept, MemoryIntercept, MessageType};
use hv_abi::register::RegisterName;
use hv_abi::run_page::{ControlPage, REGISTER_PAGE_VERSION, RegisterPage};
use hv_abi::vp::DispatchOutcome;

use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::{apic, catch, irq, time, x86};

mod migration;
mod pkru;
mod syscall;

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VPs' control blocks, XSAVE areas, and CPUID tables.
static POOL: Frames<32> = Frames::new();

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// The root pages that the case shares with hv and the child: the VP's run page, then the child's
/// low page, its reset page, a page that it may only read, its page directory, and a page that it
/// may read and write, but not execute, then the second VP's run page and a page for its XSAVE
/// state (`pkru`).
struct Shared(UnsafeCell<[Page; 10]>);

// SAFETY: only the BSP's cases use the pages, one call at a time, or an AP's call while the BSP
// waits for it.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 10]));

/// The pages of [`SHARED`].
const CONTROL: usize = 0;
const REGISTERS: usize = 1;
const LOW: usize = 2;
const RESET: usize = 3;
const READ_ONLY: usize = 4;
const DIRECTORY: usize = 5;
const NO_EXECUTE: usize = 6;
const VP1_CONTROL: usize = 7;
const VP1_REGISTERS: usize = 8;
const XSAVE_STATE: usize = 9;

/// The guest pages of the low page, which holds the real-mode IVT and the stack, of the reset
/// page, which holds the code, of the page that the child may only read, of its page directory,
/// and of the page that it may not execute.
const LOW_PAGE: u64 = 0;
const RESET_PAGE: u64 = 0xf_ffff;
const READ_ONLY_PAGE: u64 = 0x10;
const DIRECTORY_PAGE: u64 = 0x11;
const NO_EXECUTE_PAGE: u64 = 0x12;
/// The code at F000:F000, the reset page's first byte: `mov al, 42h; out E9h, al; jmp $`.
const CODE: [u8; 6] = [0xb0, 0x42, 0xe6, 0xe9, 0xeb, 0xfe];
/// The port that the code writes, the byte that it writes, and the IPs of the `out` and the spin.
const PORT: u16 = 0xe9;
const BYTE: u64 = 0x42;
const OUT_IP: u64 = 0xf002;
const SPIN_IP: u64 = 0xf004;
/// The #DB loop, in the low page, which the VP runs with CS 0, since a real-mode CS load sets CS's
/// base to its selector times 16 and leaves the reset page's alias at FFFF0000h behind: the
/// handler at 0000:0500, `iret`, the IVT's #DB entry at linear address 4, which points to it, and
/// the code at 0000:0600, `jmp $`.
const HANDLER: (usize, [u8; 1]) = (0x500, [0xcf]);
const DB_ENTRY: (usize, [u8; 4]) = (4, [0x00, 0x05, 0x00, 0x00]);
const LOOP: (usize, [u8; 2]) = (0x600, [0xeb, 0xfe]);
/// The #GP handler at 0000:0700, `mov al, 0Dh; out E9h, al; jmp $`, and the IVT's #GP entry at
/// linear address 34h, which points to it.
const GP_HANDLER: (usize, [u8; 6]) = (0x700, [0xb0, 0x0d, 0xe6, 0xe9, 0xeb, 0xfe]);
const GP_ENTRY: (usize, [u8; 4]) = (0x34, [0x00, 0x07, 0x00, 0x00]);
/// What the #GP handler writes to port E9h.
const GP_BYTE: u64 = 0x0d;
/// The code at F000:F300: `mov ecx, 49h; mov eax, 1; xor edx, edx; wrmsr`, an IBPB through
/// IA32_PRED_CMD, then `mov al, 49h; out E9h, al`, then `mov eax, 2; wrmsr`, a reserved bit, then
/// `mov al, 4Ah; out E9h, al; jmp $`.
const PRED_CMD_IP: u64 = 0xf300;
const PRED_CMD_CODE: (usize, [u8; 33]) = (
    0x300,
    [
        0x66, 0xb9, 0x49, 0x00, 0x00, 0x00, // mov ecx, 49h
        0x66, 0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
        0x66, 0x31, 0xd2, // xor edx, edx
        0x0f, 0x30, // wrmsr
        0xb0, 0x49, 0xe6, 0xe9, // mov al, 49h; out e9h, al
        0x66, 0xb8, 0x02, 0x00, 0x00, 0x00, // mov eax, 2
        0x0f, 0x30, // wrmsr
        0xb0, 0x4a, 0xe6, 0xe9, // mov al, 4ah; out e9h, al
    ],
);
/// The code at 0000:0720: `mov ecx, 49h; rdmsr; mov al, 52h; out E9h, al; jmp $`.
const RDMSR_IP: u64 = 0x720;
const RDMSR_CODE: (usize, [u8; 14]) = (
    0x720,
    [
        0x66, 0xb9, 0x49, 0x00, 0x00, 0x00, 0x0f, 0x32, 0xb0, 0x52, 0xe6, 0xe9, 0xeb, 0xfe,
    ],
);
/// The code at 0000:0740: `mov ecx, 48h; rdmsr; mov al, 48h; out E9h, al; jmp $`, a read of
/// IA32_SPEC_CTRL.
const SPEC_CTRL_IP: u64 = 0x740;
const SPEC_CTRL_CODE: (usize, [u8; 14]) = (
    0x740,
    [
        0x66, 0xb9, 0x48, 0x00, 0x00, 0x00, 0x0f, 0x32, 0xb0, 0x48, 0xe6, 0xe9, 0xeb, 0xfe,
    ],
);
/// What the read of IA32_SPEC_CTRL writes to port E9h once it completes.
const SPEC_CTRL_BYTE: u64 = 0x48;
/// The reset vector at F000:FFF0: `jmp near F000h`.
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);
/// The code at F000:F400: `mov al, cs:[2000h]; jmp $`, a read at CS's base plus
/// [`UNMAPPED_OFFSET`], which no page of the child maps.
const UNMAPPED_IP: u64 = 0xf400;
const UNMAPPED_OFFSET: u64 = 0x2000;
const UNMAPPED_CODE: (usize, [u8; 6]) = (0x400, [0x2e, 0xa0, 0x00, 0x20, 0xeb, 0xfe]);
/// The code at F000:F500: `mov ax, 1000h; mov ds, ax; mov byte [0], 1; jmp $`, a write to the
/// read-only page's first byte, at [`READ_ONLY_STORE_IP`].
const READ_ONLY_IP: u64 = 0xf500;
const READ_ONLY_STORE_IP: u64 = 0xf505;
const READ_ONLY_CODE: (usize, [u8; 12]) = (
    0x500,
    [
        0xb8, 0x00, 0x10, 0x8e, 0xd8, 0xc6, 0x06, 0x00, 0x00, 0x01, 0xeb, 0xfe,
    ],
);
/// The code at F000:F780: `jmp far 1200:0000`, to the no-execute page's first byte.
const NO_EXECUTE_IP: u64 = 0xf780;
const NO_EXECUTE_CODE: (usize, [u8; 5]) = (0x780, [0xea, 0x00, 0x00, 0x00, 0x12]);
/// What the no-execute page holds, which would write its byte to port E9h if the fetch ran:
/// `mov al, 58h; out E9h, al; jmp $`.
const NO_EXECUTE_TRAP: (usize, [u8; 6]) = (0, [0xb0, 0x58, 0xe6, 0xe9, 0xeb, 0xfe]);
/// The stack pointer that the #DB loop starts with: the low page's top.
const STACK: u64 = 0x1000;
/// The page directory's entries for 32-bit paging with 4-MByte pages (PS, writable, present):
/// the first, at byte 0, maps the low 4 MBytes, and the last, at byte FFCh, the 4 MBytes that hold
/// the reset page, each onto itself.
const LOW_PDE: (usize, [u8; 4]) = (0, 0x0000_0083u32.to_le_bytes());
const RESET_PDE: (usize, [u8; 4]) = (0xffc, 0xffc0_0083u32.to_le_bytes());
/// The code at F000:F600: `mov eax, cr4; or eax, 10h; mov cr4, eax`, CR4.PSE; `mov eax, 11000h;
/// mov cr3, eax`, the page directory; `mov eax, cr0; or eax, 80000001h; and eax, 9FFFFFFFh;
/// mov cr0, eax`, one MOV that sets PE and PG and clears CD and NW; `mov eax, cr0; out E9h, eax`;
/// then `mov eax, cr0; and eax, 7FFFFFFFh; or eax, 60000000h; mov cr0, eax`, one MOV that clears PG
/// and sets CD and NW; `mov eax, cr0; out E9h, eax; jmp $`.
const PAGING_IP: u64 = 0xf600;
const PAGING_CODE: (usize, [u8; 69]) = (
    0x600,
    [
        0x0f, 0x20, 0xe0, 0x66, 0x83, 0xc8, 0x10, 0x0f, 0x22, 0xe0, 0x66, 0xb8, 0x00, 0x10, 0x01,
        0x00, 0x0f, 0x22, 0xd8, 0x0f, 0x20, 0xc0, 0x66, 0x0d, 0x01, 0x00, 0x00, 0x80, 0x66, 0x25,
        0xff, 0xff, 0xff, 0x9f, 0x0f, 0x22, 0xc0, 0x0f, 0x20, 0xc0, 0x66, 0xe7, 0xe9, 0x0f, 0x20,
        0xc0, 0x66, 0x25, 0xff, 0xff, 0xff, 0x7f, 0x66, 0x0d, 0x00, 0x00, 0x00, 0x60, 0x0f, 0x22,
        0xc0, 0x0f, 0x20, 0xc0, 0x66, 0xe7, 0xe9, 0xeb, 0xfe,
    ],
);
/// CR0 after RESET (CD, NW, and ET), and what the VP reads back after each of [`PAGING_CODE`]'s
/// MOVs: PE, ET, and PG, then CD, NW, PE, and ET.
const RESET_CR0: u64 = 0x6000_0010;
const PAGED_CR0: u64 = 0x8000_0011;
const UNPAGED_CR0: u64 = 0x6000_0011;
/// IA32_EFER.LMA.
const EFER_LMA: u64 = 1 << 10;
/// RFLAGS with TF, and its reserved bit 1.
const SINGLE_STEP: u64 = 0x102;
/// RFLAGS bit 15, which must be clear.
const RESERVED_FLAG: u64 = 1 << 15;
/// RFLAGS.VM (bit 17), which VM entry refuses in real mode, and a value that the VP's RAX never
/// holds.
const VIRTUAL_8086: u64 = 1 << 17;
const MARKER: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// The 8259s' mask registers, and the x2APIC's timer registers.
const PIC_MASKS: [u16; 2] = [0x21, 0xa1];
const LVT_TIMER: u32 = 0x832;
const TIMER_INITIAL: u32 = 0x838;
const TIMER_DIVIDE: u32 = 0x83e;
/// The timer's count, at the APIC timer's undivided rate: a few milliseconds.
const TIMER_COUNT: u64 = 1 << 20;
/// How long the case waits for the timer's interrupt to reach the root, in microseconds.
const TIMER_WAIT_US: u64 = 1_000_000;
/// How many times the case dispatches the single-stepping VP.
const DB_RUNS: usize = 3;

/// The registers that hv switches in software beside the general ones, which a child reads with
/// MOV without an exit: CR2, DR0 to DR3, and DR6, in the order that [`SOFT_CODE`] reads them.
const SOFT: [RegisterName; 6] = [
    RegisterName::CR2,
    RegisterName::DR0,
    RegisterName::DR1,
    RegisterName::DR2,
    RegisterName::DR3,
    RegisterName::DR6,
];
/// The root's values of [`SOFT`] while the case runs, and the child's.
const ROOT_SOFT: [u64; 6] = [
    0x1111_1000,
    0x2222_2000,
    0x3333_3000,
    0x4444_4000,
    0x5555_5000,
    0xffff_0ff1,
];
const CHILD_SOFT: [u64; 6] = [0xc2c2, 0xd0d0, 0xd1d1, 0xd2d2, 0xd3d3, 0xffff_0ff2];
/// The root's values of [`SOFT`] after the case: their reset values.
const RESET_SOFT: [u64; 6] = [0, 0, 0, 0, 0, 0xffff_0ff0];
/// The DR0 that the child writes, and the IP of [`SOFT_CODE`].
const CHILD_DR0: u64 = 0xbad0;
const SOFT_IP: u64 = 0xf100;
/// The MSRs that hv switches in software and a child reads natively (`switch::SWITCHED_MSRS` but
/// IA32_XSS, whose accesses exit): their index, their name, the root's value while the case runs,
/// and the VP's. The VP's TSC_AUX is 0, the only value that a VP whose CPUID table reports neither
/// RDTSCP nor RDPID takes, and both STARs keep bits 31:0 clear, which Intel 64 processors reserve.
const MSRS: [(u32, RegisterName, u64, u64); 6] = [
    (
        0xc000_0081,
        RegisterName::STAR,
        0x0023_0010_0000_0000,
        0x0001_0002_0000_0000,
    ),
    (
        0xc000_0082,
        RegisterName::LSTAR,
        0xffff_8000_0000_1000,
        0x0000_7fff_0000_1000,
    ),
    (
        0xc000_0083,
        RegisterName::CSTAR,
        0xffff_8000_0000_2000,
        0x0000_7fff_0000_2000,
    ),
    (0xc000_0084, RegisterName::SFMASK, 0x0700, 0x0004_7700),
    (
        0xc000_0102,
        RegisterName::KERNEL_GS_BASE,
        0xffff_8000_0000_3000,
        0x0000_7fff_0000_3000,
    ),
    (0xc000_0103, RegisterName::TSC_AUX, 0xcd, 0),
];
/// The root's XCR0 while the case runs, x87 and SSE, and the VP's, its reset value, x87 alone.
const ROOT_XCR0: u64 = 3;
const CHILD_XCR0: u64 = 1;
/// The root's XMM0 low half around each dispatch, and the VP's XMM0.
const ROOT_XMM0: u64 = 0x1111_2222_3333_4444;
const CHILD_XMM0: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
/// CR4's OSFXSR and OSXSAVE, which SSE instructions and XGETBV need.
const CR4_SSE_XSAVE: u64 = (1 << 9) | (1 << 18);
/// The IP of [`XSTATE_CODE`], and how many port writes it makes.
const XSTATE_IP: u64 = 0xf200;
const XSTATE_REPORTS: usize = 2 * MSRS.len() + 2;
/// The code at F000:F200: each of [`MSRS`] read and its two halves out to port E9h, then CR4's
/// OSFXSR and OSXSAVE set, XCR0 and XMM0's low doubleword out to port E9h, and `jmp $`.
const XSTATE_CODE: (usize, [u8; 132]) = (0x200, xstate_code());

/// [`XSTATE_CODE`]'s bytes.
const fn xstate_code() -> [u8; 132] {
    let mut code = [0; 132];
    let mut k = 0;
    while k < MSRS.len() {
        let i = MSRS[k].0.to_le_bytes();
        // mov ecx, index; rdmsr; out e9h, eax; mov eax, edx; out e9h, eax
        let report = [
            0x66, 0xb9, i[0], i[1], i[2], i[3], 0x0f, 0x32, 0x66, 0xe7, 0xe9, 0x66, 0x89, 0xd0,
            0x66, 0xe7, 0xe9,
        ];
        let mut j = 0;
        while j < report.len() {
            code[k * report.len() + j] = report[j];
            j += 1;
        }
        k += 1;
    }
    let tail = [
        0x0f, 0x20, 0xe0, // mov eax, cr4
        0x66, 0x0d, 0x00, 0x02, 0x04, 0x00, // or eax, 40200h
        0x0f, 0x22, 0xe0, // mov cr4, eax
        0x66, 0x31, 0xc9, // xor ecx, ecx
        0x0f, 0x01, 0xd0, // xgetbv
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x0f, 0x7e, 0xc0, // movd eax, xmm0
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xeb, 0xfe, // jmp $
    ];
    let mut j = 0;
    while j < tail.len() {
        code[102 + j] = tail[j];
        j += 1;
    }
    code
}
/// The code at F000:F100: each of [`SOFT`] into EAX and out to port E9h, then `mov eax, BAD0h;
/// mov dr0, eax; out E9h, eax; jmp $`.
const SOFT_CODE: (usize, [u8; 50]) = (
    0x100,
    [
        0x0f, 0x20, 0xd0, 0x66, 0xe7, 0xe9, // mov eax, cr2; out e9h, eax
        0x0f, 0x21, 0xc0, 0x66, 0xe7, 0xe9, // mov eax, dr0; out e9h, eax
        0x0f, 0x21, 0xc8, 0x66, 0xe7, 0xe9, // mov eax, dr1; out e9h, eax
        0x0f, 0x21, 0xd0, 0x66, 0xe7, 0xe9, // mov eax, dr2; out e9h, eax
        0x0f, 0x21, 0xd8, 0x66, 0xe7, 0xe9, // mov eax, dr3; out e9h, eax
        0x0f, 0x21, 0xf0, 0x66, 0xe7, 0xe9, // mov eax, dr6; out e9h, eax
        0x66, 0xb8, 0xd0, 0xba, 0x00, 0x00, // mov eax, 0bad0h
        0x0f, 0x23, 0xc0, 0x66, 0xe7, 0xe9, // mov dr0, eax; out e9h, eax
        0xeb, 0xfe, // jmp $
    ],
);

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the world switch") {
        return;
    }
    let (child, built, vp1) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        exit_to_vmm(h, child);
        interrupt(h, child);
        soft_registers(h, child);
        msrs_and_xstate(h, child);
        reserved_star(h, child);
        reserved_flags(h, child);
        refused_takes_nothing(h, child);
        unmapped(h, child);
        read_only(h, child);
        pred_cmd(h, child);
        spec_ctrl(h, child);
        db_loop(h, child);
        paging(h, child);
        no_execute(h, child);
        syscall::run(h, child);
        migration::run(h, child);
        pkru::run(h, child, vp1);
    }
    if let Some(child) = child {
        teardown(h, child, vp1);
    }
}

/// Builds the child: deposits [`POOL`], creates the child and its VP 0, and its VP 1 where the CPUs
/// have protection keys (`pkru`), writes and maps its pages, and finalizes it. Returns the child,
/// if it exists, whether every step but VP 1's succeeded, and what became of VP 1.
fn setup(h: &mut Harness) -> (Option<u64>, bool, pkru::Vp1) {
    let frames: [u64; 32] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    h.check(
        "DepositMemory gives hv's pool the pages for a child",
        deposited == Status::SUCCESS,
    );
    let child = hypercall::create(0);
    h.check("CreatePartition creates a child", child.is_ok());
    let Ok(child) = child else {
        return (None, false, pkru::Vp1::Absent);
    };
    write(LOW, DB_ENTRY);
    write(LOW, HANDLER);
    write(LOW, LOOP);
    write(LOW, GP_ENTRY);
    write(LOW, GP_HANDLER);
    write(LOW, RDMSR_CODE);
    write(LOW, SPEC_CTRL_CODE);
    write(RESET, (0, CODE));
    write(RESET, SOFT_CODE);
    write(RESET, XSTATE_CODE);
    write(RESET, PRED_CMD_CODE);
    write(RESET, UNMAPPED_CODE);
    write(RESET, READ_ONLY_CODE);
    write(RESET, NO_EXECUTE_CODE);
    write(RESET, PAGING_CODE);
    write(RESET, syscall::OWN_CODE);
    write(RESET, syscall::STAR_CODE);
    write(RESET, migration::COUNT_CODE);
    write(RESET, pkru::VP1_CODE);
    write(RESET, pkru::VP0_CODE);
    write(RESET, RESET_VECTOR);
    write(DIRECTORY, LOW_PDE);
    write(DIRECTORY, RESET_PDE);
    write(NO_EXECUTE, NO_EXECUTE_TRAP);
    let input = [child, 0, frame(CONTROL), frame(REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames the VP's, which the case only reads and
    // writes as hv's run page.
    let created = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    h.check(
        "CreateVp creates VP 0 in its reset state, with its run page",
        created == Status::SUCCESS,
    );
    let vp1 = pkru::setup(h, child);
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = [
        (LOW_PAGE, LOW, all),
        (RESET_PAGE, RESET, all),
        (READ_ONLY_PAGE, READ_ONLY, Access::READ.0),
        (DIRECTORY_PAGE, DIRECTORY, all),
        (
            NO_EXECUTE_PAGE,
            NO_EXECUTE,
            Access::READ.0 | Access::WRITE.0,
        ),
    ]
    .into_iter()
    .all(|(page, i, rights)| map(child, page, frame(i), rights) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's low page, reset page, read-only page, page directory, and \
         no-execute page",
        mapped,
    );
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && created == Status::SUCCESS
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built, vp1)
}

/// The port write ends the dispatch with an exit for the VMM, whose message describes it.
fn exit_to_vmm(h: &mut Harness, child: u64) {
    let outcome = dispatch(child);
    let message = control().message;
    h.check(
        "DispatchVp returns EXIT at the VP's port write",
        outcome == Ok(DispatchOutcome::EXIT),
    );
    // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    h.check(
        "the exit message is the port write, with its port, byte, and instruction",
        message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT
            && io.header.access_type == AccessType::WRITE
            && io.rax & 0xff == BYTE
            && io.header.rip == OUT_IP
            && io.header.instruction_length_and_cr8 & 0xf == 2,
    );
    let registers = registers();
    // SAFETY: as in `control`.
    let (version, valid, dirty, rax, rip, segments) = unsafe {
        (
            (&raw const (*registers).version).read_volatile(),
            (&raw const (*registers).is_valid).read_volatile(),
            (&raw const (*registers).dirty).read_volatile(),
            (&raw const (*registers).gp).read_volatile()[0],
            (&raw const (*registers).rip).read_volatile(),
            (&raw const (*registers).segments).read_volatile(),
        )
    };
    // The segments are ES, CS, SS, DS, FS, and GS, CS still the reset state's.
    let (cs, ds) = (segments[1], segments[3]);
    h.check(
        "the register page holds the VP's registers at the exit, with no field dirty",
        version == REGISTER_PAGE_VERSION
            && valid == 1
            && dirty == 0
            && rax & 0xff == BYTE
            && rip == OUT_IP
            && (cs.selector, cs.base) == (0xf000, 0xffff_0000)
            && (ds.selector, ds.limit) == (0, 0xffff),
    );
}

/// A physical interrupt ends a dispatch of the spinning VP with nothing for the VMM, and stays
/// pending for the root, which takes it.
fn interrupt(h: &mut Harness, child: u64) {
    // The VMM completes the port write.
    set_rip(SPIN_IP);
    for port in PIC_MASKS {
        // SAFETY: masking the 8259's inputs only keeps their interrupts away.
        unsafe { x86::outb(port, 0xff) };
    }
    let id = apic::id();
    let before = irq::taken(id);
    // SAFETY: a one-shot timer interrupt on irq's vector, which its handler counts and acknowledges.
    let armed = unsafe {
        catch::wrmsr(TIMER_DIVIDE, 0b1011)
            .and_then(|()| catch::wrmsr(LVT_TIMER, irq::VECTOR))
            .and_then(|()| catch::wrmsr(TIMER_INITIAL, TIMER_COUNT))
    };
    h.check("the root arms its APIC timer", armed.is_ok());
    if armed.is_err() {
        // Nothing else would end the dispatch: the VP spins without exits, and the 8259 is masked.
        return;
    }
    let outcome = dispatch(child);
    x86::sti();
    let taken = time::wait_for(TIMER_WAIT_US, || irq::taken(id) > before);
    x86::cli();
    h.check(
        "a physical interrupt ends the dispatch with INTERRUPTED",
        outcome == Ok(DispatchOutcome::INTERRUPTED),
    );
    h.check("the interrupt reaches the root", taken);
    h.check("the VP still spins", registers_rip() == SPIN_IP);
}

/// The VP reads its own CR2, DR0 to DR3, and DR6, never the root's; its DR0 write stays its own,
/// and the root gets its own values back.
fn soft_registers(h: &mut Harness, child: u64) {
    let input = SOFT
        .into_iter()
        .zip(CHILD_SOFT)
        .flat_map(|(name, value)| [u64::from(name.0), 0, value, 0]);
    let header = [child, (SOFT.len() as u64) << 32];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    let set = status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_VP_REGISTERS),
            header.into_iter().chain(input),
        )
    });
    h.check(
        "SetVpRegisters sets the VP's CR2, DR0 to DR3, and DR6",
        set == Status::SUCCESS,
    );
    set_rip(SOFT_IP);
    // SAFETY: no breakpoint is enabled, and the payload takes no page fault that reads CR2.
    unsafe { write_soft(ROOT_SOFT) };
    let mut seen = [0; SOFT.len() + 1];
    let mut exits = true;
    for value in &mut seen {
        let outcome = dispatch(child);
        let message = control().message;
        // SAFETY: as in `exit_to_vmm`.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        exits &= outcome == Ok(DispatchOutcome::EXIT)
            && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT;
        *value = io.rax & 0xffff_ffff;
        set_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    let root = read_soft();
    // SAFETY: as above.
    unsafe { write_soft(RESET_SOFT) };
    h.check("the VP exits at each of its port writes", exits);
    let what = "the VP reads its own CR2, DR0 to DR3, and DR6, not the root's";
    if seen[..SOFT.len()] == CHILD_SOFT {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} (read {seen:x?})"), false);
    }
    let what = "the root gets its own CR2, DR0 to DR3, and DR6 back";
    if root == ROOT_SOFT {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} (has {root:x?})"), false);
    }
    h.check(
        "the VP's DR0 write stays the VP's",
        register(child, RegisterName::DR0) == Ok(CHILD_DR0),
    );
}

/// GetVpRegisters of one register of VP 0 of `child`: its value, or the status.
fn register(child: u64, name: RegisterName) -> Result<u64, Status> {
    let input = [child, 1 << 32, u64::from(name.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// Sets this CPU's CR2, DR0 to DR3, and DR6 to `v`, in [`SOFT`]'s order.
///
/// # Safety
///
/// No breakpoint is enabled, and nothing reads CR2 for a page fault meanwhile.
unsafe fn write_soft(v: [u64; 6]) {
    // SAFETY: as the caller guarantees; DR6's values fit its 32 bits.
    unsafe {
        asm!("mov cr2, {}", in(reg) v[0], options(nostack, preserves_flags));
        asm!("mov dr0, {}", in(reg) v[1], options(nostack, preserves_flags));
        asm!("mov dr1, {}", in(reg) v[2], options(nostack, preserves_flags));
        asm!("mov dr2, {}", in(reg) v[3], options(nostack, preserves_flags));
        asm!("mov dr3, {}", in(reg) v[4], options(nostack, preserves_flags));
        asm!("mov dr6, {}", in(reg) v[5], options(nostack, preserves_flags));
    }
}

/// This CPU's CR2, DR0 to DR3, and DR6, in [`SOFT`]'s order.
fn read_soft() -> [u64; 6] {
    let mut v = [0; 6];
    // SAFETY: reading the control and debug registers has no side effects at CPL 0.
    unsafe {
        asm!("mov {}, cr2", out(reg) v[0], options(nomem, nostack, preserves_flags));
        asm!("mov {}, dr0", out(reg) v[1], options(nomem, nostack, preserves_flags));
        asm!("mov {}, dr1", out(reg) v[2], options(nomem, nostack, preserves_flags));
        asm!("mov {}, dr2", out(reg) v[3], options(nomem, nostack, preserves_flags));
        asm!("mov {}, dr3", out(reg) v[4], options(nomem, nostack, preserves_flags));
        asm!("mov {}, dr6", out(reg) v[5], options(nomem, nostack, preserves_flags));
    }
    v
}

/// The VP runs with its own MSRs that hv switches in software, its own XCR0, and its own XMM0,
/// never the root's, and the root gets its own back.
fn msrs_and_xstate(h: &mut Harness, child: u64) {
    let input = MSRS
        .into_iter()
        .flat_map(|(_, name, _, value)| [u64::from(name.0), 0, value, 0])
        .chain([
            u64::from(RegisterName::XMM0.0),
            0,
            CHILD_XMM0 as u64,
            (CHILD_XMM0 >> 64) as u64,
        ]);
    let header = [child, (MSRS.len() as u64 + 1) << 32];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    let set = status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_VP_REGISTERS),
            header.into_iter().chain(input),
        )
    });
    h.check(
        "SetVpRegisters sets the VP's switched MSRs and XMM0",
        set == Status::SUCCESS,
    );
    let saved: [u64; 6] = core::array::from_fn(|k| catch::rdmsr(MSRS[k].0).unwrap_or(0));
    let cr4 = x86::cr4();
    // SAFETY: the root's values of these MSRs only matter to SYSCALL, SWAPGS, and RDTSCP, which
    // the payload doesn't use, and SSE and XSAVE state, which it doesn't use either.
    let prepared = unsafe {
        MSRS.into_iter()
            .try_for_each(|(index, _, value, _)| catch::wrmsr(index, value))
            .and_then(|()| catch::write_cr4(cr4 | CR4_SSE_XSAVE))
    };
    h.check(
        "the root sets its own switched MSRs, and turns on SSE and XSAVE",
        prepared.is_ok(),
    );
    if prepared.is_err() {
        // SAFETY: as above, putting back the root's own values of what the preparation set.
        unsafe { put_back(cr4, &saved) };
        return;
    }
    let xcr0 = xgetbv();
    // SAFETY: x87 and SSE are valid in XCR0 wherever XSAVE is.
    unsafe { xsetbv(ROOT_XCR0) };
    set_rip(XSTATE_IP);
    let mut seen = [0; XSTATE_REPORTS];
    let (mut exits, mut kept) = (true, true);
    for value in &mut seen {
        let (outcome, xmm0) = dispatch_keeping_xmm0(child);
        let message = control().message;
        // SAFETY: as in `exit_to_vmm`.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        exits &= outcome == Ok(DispatchOutcome::EXIT)
            && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT;
        kept &= xmm0 == ROOT_XMM0;
        *value = io.rax & 0xffff_ffff;
        set_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    let root: [u64; 6] = core::array::from_fn(|k| catch::rdmsr(MSRS[k].0).unwrap_or(0));
    let root_xcr0 = xgetbv();
    // SAFETY: as above, putting back the root's own values.
    unsafe {
        xsetbv(xcr0);
        put_back(cr4, &saved);
    }
    h.check("the VP exits at each of its port writes", exits);
    let want: [u64; 2 * MSRS.len()] =
        core::array::from_fn(|k| (MSRS[k / 2].3 >> (32 * (k % 2))) & 0xffff_ffff);
    let what = "the VP reads its own STAR, LSTAR, CSTAR, FMASK, KERNEL_GS_BASE, and TSC_AUX";
    if seen[..want.len()] == want {
        h.check(what, true);
    } else {
        h.check(
            format_args!("{what} (read {:x?})", &seen[..want.len()]),
            false,
        );
    }
    let what = "the VP runs with its own XCR0 and XMM0";
    let own = [CHILD_XCR0, CHILD_XMM0 as u64 & 0xffff_ffff];
    if seen[want.len()..] == own {
        h.check(what, true);
    } else {
        h.check(
            format_args!("{what} (read {:x?})", &seen[want.len()..]),
            false,
        );
    }
    let what = "the root gets its own switched MSRs back";
    if root == MSRS.map(|m| m.2) {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} (has {root:x?})"), false);
    }
    h.check(
        "the root gets its own XCR0 and XMM0 back",
        root_xcr0 == ROOT_XCR0 && kept,
    );
}

/// Puts back the root's CR4, `cr4`, and its values of the MSRs that `msrs_and_xstate` sets,
/// `saved`, as far as the CPU takes them.
///
/// # Safety
///
/// As in `msrs_and_xstate`: the payload doesn't use these MSRs, or SSE and XSAVE state.
unsafe fn put_back(cr4: u64, saved: &[u64; 6]) {
    // SAFETY: as the caller vouches.
    unsafe {
        let _ = catch::write_cr4(cr4);
        for (k, (index, ..)) in MSRS.into_iter().enumerate() {
            let _ = catch::wrmsr(index, saved[k]);
        }
    }
}

/// SetVpRegisters takes a STAR that sets bits 31:0 where the VP's processors do. Intel 64
/// processors reserve them, and WRMSR faults on them, so under VMX it refuses the STAR with
/// INVALID_REGISTER_VALUE; AMD's take them as legacy mode's SYSCALL target (`syscall`), so under
/// SVM it sets the STAR, and GetVpRegisters reads it back. The VP then gets its STAR without them
/// back.
fn reserved_star(h: &mut Harness, child: u64) {
    const STAR: u64 = 0x0001_0002_0003_0004;
    let set = set_register(child, RegisterName::STAR, STAR);
    if x86::vmmcall() {
        h.check(
            "SetVpRegisters sets a STAR with bits 31:0, which AMD's processors take",
            set == Status::SUCCESS && register(child, RegisterName::STAR) == Ok(STAR),
        );
    } else {
        h.check(
            "SetVpRegisters refuses a STAR that sets bits 31:0, which Intel 64 processors reserve",
            set == Status::INVALID_REGISTER_VALUE,
        );
    }
    h.check(
        "SetVpRegisters gives the VP back a STAR without bits 31:0",
        set_register(child, RegisterName::STAR, 0) == Status::SUCCESS,
    );
}

/// DispatchVp refuses a dirty RFLAGS that sets reserved bit 15 with INVALID_REGISTER_VALUE, as
/// SetVpRegisters would, before it takes any dirty field: RFLAGS stays dirty.
fn reserved_flags(h: &mut Harness, child: u64) {
    let registers = registers();
    // SAFETY: as in `db_loop`.
    let (rflags, dirty) = unsafe {
        let rflags = (&raw const (*registers).rflags).read_volatile();
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).rflags).write_volatile(rflags | RESERVED_FLAG);
        (&raw mut (*registers).dirty).write_volatile(dirty | RegisterPage::DIRTY_FLAGS);
        (rflags, dirty)
    };
    let refused = dispatch(child) == Err(Status::INVALID_REGISTER_VALUE);
    // SAFETY: as in `db_loop`.
    let left = unsafe { (&raw const (*registers).dirty).read_volatile() };
    h.check(
        "DispatchVp refuses a dirty RFLAGS that sets reserved bit 15, and leaves it dirty",
        refused && left & RegisterPage::DIRTY_FLAGS != 0,
    );
    // SAFETY: as in `db_loop`.
    unsafe {
        (&raw mut (*registers).rflags).write_volatile(rflags);
        (&raw mut (*registers).dirty).write_volatile(dirty);
    }
}

/// A VP's read of a guest page that its partition doesn't map exits to the VMM with a memory
/// message for the page: hv's walk of the partition's nested tables finds that the nested page
/// fault (an EPT violation under VMX) isn't spurious.
fn unmapped(h: &mut Harness, child: u64) {
    set_rip(UNMAPPED_IP);
    let outcome = dispatch(child);
    let message = control().message;
    // SAFETY: the payload holds at least a MemoryIntercept, which is plain data.
    let memory = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<MemoryIntercept>()
            .read_unaligned()
    };
    let what = "a VP's read of an unmapped guest page exits to the VMM with the page's address";
    let gpa = memory.header.cs.base + UNMAPPED_OFFSET;
    // Paging is off in real mode, so the read's linear address is its guest-physical one, which
    // the message gives as a GVA that translates to the GPA (access_info bits 0 and 1), where the
    // backend reports one.
    let (gva, info) = linear(gpa);
    if outcome == Ok(DispatchOutcome::EXIT)
        && message.header.kind == MessageType::UNMAPPED_GPA
        && memory.header.access_type == AccessType::READ
        && memory.header.rip == UNMAPPED_IP
        && memory.gpa == gpa
        && memory.gva == gva
        && memory.access_info == info
    {
        h.check(what, true);
    } else {
        let kind = message.header.kind.0;
        h.check(
            format_args!(
                "{what} (got {outcome:?}, message {kind:#x}, GPA {:#x}, GVA {:#x}, access info \
                 {:#x}, RIP {:#x})",
                memory.gpa, memory.gva, memory.access_info, memory.header.rip
            ),
            false,
        );
    }
}

/// A VP's write to a page that its partition maps read-only exits to the VMM with a GPA_INTERCEPT
/// message for the page: hv's walk of the partition's nested tables finds the page, whose rights
/// deny the write.
fn read_only(h: &mut Harness, child: u64) {
    set_rip(READ_ONLY_IP);
    let outcome = dispatch(child);
    let message = control().message;
    // SAFETY: the payload holds at least a MemoryIntercept, which is plain data.
    let memory = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<MemoryIntercept>()
            .read_unaligned()
    };
    let what = "a VP's write to a read-only page exits to the VMM with GPA_INTERCEPT";
    // As for the unmapped read, real mode's linear address is the GPA.
    let (gva, info) = linear(READ_ONLY_PAGE << 12);
    if outcome == Ok(DispatchOutcome::EXIT)
        && message.header.kind == MessageType::GPA_INTERCEPT
        && memory.header.access_type == AccessType::WRITE
        && memory.header.rip == READ_ONLY_STORE_IP
        && memory.gpa == READ_ONLY_PAGE << 12
        && memory.gva == gva
        && memory.access_info == info
    {
        h.check(what, true);
    } else {
        let kind = message.header.kind.0;
        h.check(
            format_args!(
                "{what} (got {outcome:?}, message {kind:#x}, GPA {:#x}, GVA {:#x}, access info \
                 {:#x}, RIP {:#x})",
                memory.gpa, memory.gva, memory.access_info, memory.header.rip
            ),
            false,
        );
    }
}

/// The GVA and the access info that a memory message gives for an access at the real-mode linear
/// address `address`: the address, valid and translating to the GPA, under VMX, whose EPT
/// violations report it; under SVM, on the processors whose hypercalls execute VMMCALL, none,
/// since its nested page faults don't report one (docs/abi.md, "Exit messages").
fn linear(address: u64) -> (u64, u8) {
    if x86::vmmcall() {
        (0, 0)
    } else {
        (address, 0b11)
    }
}

/// A DispatchVp that fails the entry checks takes none of the VMM's register-page fields: with a
/// dirty RAX and a dirty RFLAGS that sets VM, which VM entry refuses in real mode, the call fails
/// with INVALID_REGISTER_VALUE, both fields stay dirty, and hv's copy of RAX shows once the VMM
/// drops its changes. It runs only from real mode with neither field dirty: elsewhere VM would
/// enter virtual-8086 mode and the VP would run with nothing to end its run, and a field that was
/// already dirty would hide hv's copy of RAX.
fn refused_takes_nothing(h: &mut Harness, child: u64) {
    let what =
        "a DispatchVp that fails the entry checks takes none of the VMM's register-page fields";
    let real = register(child, RegisterName::CR0).is_ok_and(|cr0| cr0 & 1 == 0);
    let before = register(child, RegisterName::RAX);
    let both = RegisterPage::DIRTY_GENERAL_PURPOSE | RegisterPage::DIRTY_FLAGS;
    let registers = registers();
    // SAFETY: as in `db_loop`.
    let dirty = unsafe { (&raw const (*registers).dirty).read_volatile() };
    if !real || dirty & both != 0 {
        h.check(
            format_args!("{what} (real mode {real}, dirty {dirty:#x} before)"),
            false,
        );
        return;
    }
    // SAFETY: as in `db_loop`.
    let (gp, rflags) = unsafe {
        let gp = (&raw const (*registers).gp).read_volatile();
        let rflags = (&raw const (*registers).rflags).read_volatile();
        let mut marked = gp;
        marked[0] = MARKER;
        (&raw mut (*registers).gp).write_volatile(marked);
        (&raw mut (*registers).rflags).write_volatile(rflags | VIRTUAL_8086);
        (&raw mut (*registers).dirty).write_volatile(dirty | both);
        (gp, rflags)
    };
    let outcome = dispatch(child);
    // SAFETY: as in `db_loop`.
    let left = unsafe { (&raw const (*registers).dirty).read_volatile() };
    // SAFETY: as in `db_loop`.
    unsafe {
        (&raw mut (*registers).gp).write_volatile(gp);
        (&raw mut (*registers).rflags).write_volatile(rflags);
        (&raw mut (*registers).dirty).write_volatile(dirty);
    }
    let after = register(child, RegisterName::RAX);
    if outcome == Err(Status::INVALID_REGISTER_VALUE)
        && left & both == both
        && before.is_ok()
        && after == before
    {
        h.check(what, true);
    } else {
        h.check(
            format_args!(
                "{what} (got {outcome:?}, dirty {left:#x}, RAX {before:x?} then {after:x?})"
            ),
            false,
        );
    }
}

/// SetVpRegisters of one register of VP 0 of `child`.
fn set_register(child: u64, name: RegisterName, value: u64) -> Status {
    let input = [child, 1 << 32, u64::from(name.0), 0, value, 0];
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_REGISTERS), input) })
}

/// A VP's IBPB, a write of 1 to IA32_PRED_CMD, runs in hv without an exit to the VMM, and its
/// writes that set a reserved bit and its reads of the MSR raise #GP, as on the CPU (a write of 0
/// commands nothing, which hv completes). On a CPU without IBPB, as hv-vp's `Enumerated::choose`
/// decides it from CPUID (neither Intel's IBRS_IBPB nor AMD's IBPB), every access raises #GP, so
/// only the IBPB is checked: the #GP handler spins after its OUT, which leaves nothing for the
/// sequence's later dispatches to run.
fn pred_cmd(h: &mut Harness, child: u64) {
    // Bit 26 of leaf 7's EDX, and bit 12 of leaf 80000008H's EBX.
    const IBRS_IBPB: u32 = 1 << 26;
    const AMD_IBPB: u32 = 1 << 12;
    let intel = x86::cpuid(0, 0).eax >= 7 && x86::cpuid(7, 0).edx & IBRS_IBPB != 0;
    let amd = x86::cpuid(0x8000_0000, 0).eax >= 0x8000_0008
        && x86::cpuid(0x8000_0008, 0).ebx & AMD_IBPB != 0;
    set_rsp(STACK);
    set_rip(PRED_CMD_IP);
    if !intel && !amd {
        let outcome = dispatch(child);
        let message = control().message;
        // SAFETY: as in `exit_to_vmm`.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        h.check(
            "a VP's IBPB raises #GP on a CPU without IBPB",
            outcome == Ok(DispatchOutcome::EXIT)
                && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
                && io.rax & 0xff == GP_BYTE,
        );
        h.skip(
            "a VP's IBPB runs in hv without an exit to the VMM",
            "the CPU has no IBPB",
        );
        return;
    }
    let mut seen = [0; 3];
    let mut exits = true;
    for (k, value) in seen.iter_mut().enumerate() {
        if k == 2 {
            // The #GP handler left CS 0: the RDMSR is in the low page.
            set_rip(RDMSR_IP);
        }
        let outcome = dispatch(child);
        let message = control().message;
        // SAFETY: as in `exit_to_vmm`.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        exits &= outcome == Ok(DispatchOutcome::EXIT)
            && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT;
        *value = io.rax & 0xff;
        set_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    let what = "a VP's IBPB runs in hv without an exit to the VMM";
    if exits && seen[0] == 0x49 {
        h.check(what, true);
    } else {
        let kind = control().message.header.kind.0;
        h.check(
            format_args!("{what} (read {seen:x?}, last message {kind:#x})"),
            false,
        );
    }
    h.check(
        "a VP's write of a reserved IA32_PRED_CMD bit raises #GP",
        seen[1] == GP_BYTE,
    );
    h.check(
        "a VP's read of IA32_PRED_CMD raises #GP",
        seen[2] == GP_BYTE,
    );
}

/// A VP reads IA32_SPEC_CTRL natively where hv switches the MSR, which it does where the CPUs list
/// the MSR in CPUID, as the root sees it too: leaf 7's EDX with IBRS_IBPB, STIBP, or SSBD, or AMD's
/// leaf 80000008H's EBX with IBRS, STIBP, or SSBD. Elsewhere, the VP's read raises #GP from hv
/// rather than exiting to the VMM, since a child's default MSR policy holds the MSR.
fn spec_ctrl(h: &mut Harness, child: u64) {
    // Bits 26, 27, and 31 of leaf 7's EDX, and bits 14, 15, and 24 of leaf 80000008H's EBX.
    const SPEC_CTRL_MSR: u32 = 0x8c00_0000;
    const AMD_SPEC_CTRL_MSR: u32 = 0x0100_c000;
    let intel = x86::cpuid(0, 0).eax >= 7 && x86::cpuid(7, 0).edx & SPEC_CTRL_MSR != 0;
    let amd = x86::cpuid(0x8000_0000, 0).eax >= 0x8000_0008
        && x86::cpuid(0x8000_0008, 0).ebx & AMD_SPEC_CTRL_MSR != 0;
    // hv decides from the online CPUs' CPUID (`mitigation::share`), which this takes to list the
    // MSR as this CPU does: a CPU whose controls differ from the bootstrap processor's runs no
    // children.
    let switched = intel || amd;
    set_rip(SPEC_CTRL_IP);
    let registers = registers();
    // SAFETY: as in `db_loop`. The code is in the low page, at CS 0.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = STACK;
        (&raw mut (*registers).gp).write_volatile(gp);
        let mut segments = (&raw const (*registers).segments).read_volatile();
        segments[1].selector = 0;
        segments[1].base = 0;
        (&raw mut (*registers).segments).write_volatile(segments);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(
            dirty | RegisterPage::DIRTY_GENERAL_PURPOSE | RegisterPage::DIRTY_SEGMENTS,
        );
    }
    let outcome = dispatch(child);
    let message = control().message;
    // SAFETY: as in `exit_to_vmm`.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    let exited = outcome == Ok(DispatchOutcome::EXIT)
        && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
        && io.port == PORT;
    let native = "a VP reads IA32_SPEC_CTRL natively where hv switches the MSR";
    let raises = "a VP's read of IA32_SPEC_CTRL raises #GP where hv doesn't switch the MSR";
    let (what, expected) = if switched {
        (native, SPEC_CTRL_BYTE)
    } else {
        (raises, GP_BYTE)
    };
    if exited && io.rax & 0xff == expected {
        h.check(what, true);
    } else {
        let kind = message.header.kind.0;
        h.check(
            format_args!("{what} (read {:#x}, message {kind:#x})", io.rax & 0xff),
            false,
        );
    }
    if switched {
        h.skip(raises, "the CPUs have IA32_SPEC_CTRL");
    } else {
        h.skip(native, "the CPUs have no IA32_SPEC_CTRL");
    }
}

/// Sets the VP's RSP through its register page, the other general registers as they are.
fn set_rsp(rsp: u64) {
    let registers = registers();
    // SAFETY: as in `db_loop`.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = rsp;
        (&raw mut (*registers).gp).write_volatile(gp);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(dirty | RegisterPage::DIRTY_GENERAL_PURPOSE);
    }
}

/// DispatchVp of VP 0 of `child`, with [`ROOT_XMM0`] in the root's XMM0 around the hypercall: the
/// outcome, and the root's XMM0 low half after it.
fn dispatch_keeping_xmm0(child: u64) -> (Result<DispatchOutcome, Status>, u64) {
    let control = Control::fast(CallCode::DISPATCH_VP).0;
    let (result, rdx, after): (u64, u64, u64);
    // The hypercall instruction is VMCALL, or VMMCALL where `x86::vmmcall` says so.
    macro_rules! dispatch {
        ($instruction:literal) => {
            asm!(
                "mov rax, {x}",
                ".byte 0x66, 0x48, 0x0f, 0x6e, 0xc0",
                $instruction,
                "mov {result}, rax",
                ".byte 0x66, 0x48, 0x0f, 0x7e, 0xc0",
                x = in(reg) ROOT_XMM0,
                result = out(reg) result,
                out("rax") after,
                inout("rcx") control => _,
                inout("rdx") child => rdx,
                inout("r8") 0u64 => _,
                options(nostack),
            )
        };
    }
    // SAFETY: DispatchVp touches only the VP's run page, and hv preserves the registers that the
    // call doesn't return. The payload's code never uses XMM registers (its target has no SSE), so
    // writing XMM0 disturbs nothing; the bytes are MOVQ XMM0, RAX and MOVQ RAX, XMM0, which the
    // root can run with CR4.OSFXSR set.
    unsafe {
        if x86::vmmcall() {
            dispatch!("vmmcall");
        } else {
            dispatch!("vmcall");
        }
    }
    let status = CallResult(result).status();
    let outcome = if status == Status::SUCCESS {
        Ok(DispatchOutcome(rdx))
    } else {
        Err(status)
    };
    (outcome, after)
}

/// XCR0.
fn xgetbv() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: XGETBV of XCR0 only reads it, and the caller set CR4.OSXSAVE.
    unsafe {
        asm!("xgetbv", in("ecx") 0u32, out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags));
    }
    u64::from(high) << 32 | u64::from(low)
}

/// Sets XCR0 to `value`.
///
/// # Safety
///
/// CR4.OSXSAVE is set, and `value` is a valid XCR0 that leaves the payload's state alone.
unsafe fn xsetbv(value: u64) {
    // SAFETY: as the caller guarantees.
    unsafe {
        asm!(
            "xsetbv",
            in("ecx") 0u32,
            in("eax") value as u32,
            in("edx") (value >> 32) as u32,
            options(nomem, nostack, preserves_flags),
        );
    }
}

/// A VP that single-steps, each step a #DB that hv reflects, returns the CPU to the root.
fn db_loop(h: &mut Harness, child: u64) {
    set_rip(LOOP.0 as u64);
    let registers = registers();
    // SAFETY: the register page is the VP's, which hv rewrote when the last dispatch ended, and no
    // dispatch runs now.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[4] = STACK;
        (&raw mut (*registers).gp).write_volatile(gp);
        let mut segments = (&raw const (*registers).segments).read_volatile();
        segments[1].selector = 0;
        segments[1].base = 0;
        (&raw mut (*registers).segments).write_volatile(segments);
        (&raw mut (*registers).rflags).write_volatile(SINGLE_STEP);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(
            dirty
                | RegisterPage::DIRTY_GENERAL_PURPOSE
                | RegisterPage::DIRTY_SEGMENTS
                | RegisterPage::DIRTY_FLAGS,
        );
    }
    let mut outcomes = [Ok(DispatchOutcome::INTERRUPTED); DB_RUNS];
    for outcome in &mut outcomes {
        *outcome = dispatch(child);
    }
    let returned = outcomes == [Ok(DispatchOutcome::INTERRUPTED); DB_RUNS];
    let what = "a VP in a #DB loop doesn't keep the CPU: each dispatch returns INTERRUPTED";
    if returned {
        h.check(what, true);
    } else {
        let kind = control().message.header.kind.0;
        h.check(
            format_args!("{what} (got {outcomes:?}, last message {kind:#x})"),
            false,
        );
    }
}

/// A VP's MOV to CR0 that turns paging on and clears CD and NW at once exits, since hv owns CD
/// and NW, and hv applies it as the processor would: the VP runs on, paged through its page
/// directory, and reads back the CR0 that it wrote. So does a MOV that turns paging off and sets
/// CD and NW. IA32_EFER.LMA stays clear, without IA32_EFER.LME, and GetVpRegisters reads the last
/// CR0.
fn paging(h: &mut Harness, child: u64) {
    // The #DB loop left CS at 0 and RFLAGS.TF set: the code runs at F000:F600 through the reset
    // CS's base, with no single step.
    let reset = real_mode(child, PAGING_IP);
    let mut seen = [0; 2];
    let mut exits = reset;
    for value in &mut seen {
        let outcome = dispatch(child);
        let message = control().message;
        // SAFETY: as in `exit_to_vmm`.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        exits &= outcome == Ok(DispatchOutcome::EXIT)
            && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
            && io.port == PORT;
        *value = io.rax & 0xffff_ffff;
        set_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    let what = "a VP's MOV to CR0 that turns paging on and clears CD and NW runs in hv";
    if exits && seen[0] == PAGED_CR0 {
        h.check(what, true);
    } else {
        let kind = control().message.header.kind.0;
        h.check(
            format_args!("{what} (read {seen:x?}, last message {kind:#x})"),
            false,
        );
    }
    h.check(
        "a VP's MOV to CR0 that turns paging off and sets CD and NW runs in hv",
        seen[1] == UNPAGED_CR0,
    );
    let efer = register(child, RegisterName::EFER);
    h.check(
        "GetVpRegisters reads the VP's last CR0, and IA32_EFER.LMA stays clear",
        register(child, RegisterName::CR0) == Ok(UNPAGED_CR0)
            && efer.is_ok_and(|efer| efer & EFER_LMA == 0),
    );
}

/// Puts the VP back in real mode with the reset state's CR0, at F000:`ip`, with no single step
/// and no event to deliver, which the #DB loop may have left and the VMM drops: CR0 through
/// SetVpRegisters, and CS, RFLAGS, and RIP through the register page. Returns whether
/// SetVpRegisters succeeded.
fn real_mode(child: u64, ip: u64) -> bool {
    let reset = [
        (RegisterName::CR0, RESET_CR0),
        (RegisterName::PENDING_INTERRUPTION, 0),
    ]
    .into_iter()
    .all(|(name, value)| set_register(child, name, value) == Status::SUCCESS);
    let registers = registers();
    // SAFETY: as in `db_loop`.
    unsafe {
        let mut segments = (&raw const (*registers).segments).read_volatile();
        segments[1].selector = 0xf000;
        segments[1].base = 0xffff_0000;
        (&raw mut (*registers).segments).write_volatile(segments);
        (&raw mut (*registers).rflags).write_volatile(2);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_SEGMENTS | RegisterPage::DIRTY_FLAGS);
    }
    set_rip(ip);
    reset
}

/// A VP's fetch from a page that its partition maps readable and writable, but not executable,
/// exits to the VMM with a GPA_INTERCEPT message for the page, an execute access: hv's walk of the
/// partition's nested tables, EPT or NPT, whose NX bit it reads, finds that the rights deny the
/// fetch, so the fault isn't spurious.
fn no_execute(h: &mut Harness, child: u64) {
    let reset = real_mode(child, NO_EXECUTE_IP);
    let outcome = dispatch(child);
    let message = control().message;
    // SAFETY: as in `unmapped`.
    let memory = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<MemoryIntercept>()
            .read_unaligned()
    };
    let what = "a VP's fetch from a page that it may read and write, but not execute, exits to \
                the VMM with GPA_INTERCEPT";
    // The far jump left IP 0 at CS's base, the page, which real mode's linear address is.
    let gpa = NO_EXECUTE_PAGE << 12;
    let (gva, info) = linear(gpa);
    if reset
        && outcome == Ok(DispatchOutcome::EXIT)
        && message.header.kind == MessageType::GPA_INTERCEPT
        && memory.header.access_type == AccessType::EXECUTE
        && (memory.header.cs.base, memory.header.rip) == (gpa, 0)
        && memory.gpa == gpa
        && memory.gva == gva
        && memory.access_info == info
    {
        h.check(what, true);
    } else {
        let (kind, access) = (message.header.kind.0, memory.header.access_type.0);
        h.check(
            format_args!(
                "{what} (set {reset}, got {outcome:?}, message {kind:#x}, access {access}, GPA \
                 {:#x}, GVA {:#x}, access info {:#x}, CS base {:#x}, RIP {:#x})",
                memory.gpa,
                memory.gva,
                memory.access_info,
                memory.header.cs.base,
                memory.header.rip
            ),
            false,
        );
    }
}

/// Deletes the VPs, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64, vp1: pkru::Vp1) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the idle VP", deleted == Status::SUCCESS);
    pkru::teardown(h, child, vp1);
    let unmapped = [
        LOW_PAGE,
        RESET_PAGE,
        READ_ONLY_PAGE,
        DIRECTORY_PAGE,
        NO_EXECUTE_PAGE,
    ]
    .into_iter()
    .all(|page| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    h.check(
        "WithdrawMemory gives the root its pages back",
        hypercall::drain() == Status::NO_RESOURCES,
    );
}

/// DispatchVp of VP 0 of `child`: its outcome, or the status that it failed with.
fn dispatch(child: u64) -> Result<DispatchOutcome, Status> {
    match fast(CallCode::DISPATCH_VP, child, 0) {
        Ok(regs) if regs.result.status() == Status::SUCCESS => Ok(DispatchOutcome(regs.rdx)),
        regs => Err(status(regs)),
    }
}

/// After a dispatch that ended with `outcome`, the doubleword that the VP wrote to port E9h, if it
/// ended there; the VMM then completes the write, moving RIP past it.
fn written(outcome: Result<DispatchOutcome, Status>) -> Option<u64> {
    let message = control().message;
    // SAFETY: as in `exit_to_vmm`.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    let wrote = outcome == Ok(DispatchOutcome::EXIT)
        && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT
        && io.port == PORT;
    if wrote {
        set_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    wrote.then_some(io.rax & 0xffff_ffff)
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

/// MapGpaPages of root frame `frame` at guest page `page` of `child`, readable, writable, and
/// executable.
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

/// The run page's register page.
fn registers() -> *mut RegisterPage {
    page(REGISTERS).cast()
}

/// The VP's RIP, from its register page.
fn registers_rip() -> u64 {
    // SAFETY: as in `control`.
    unsafe { (&raw const (*registers()).rip).read_volatile() }
}

/// Sets the VP's RIP through its register page, as a VMM that completes an instruction does.
fn set_rip(rip: u64) {
    let registers = registers();
    // SAFETY: as in `db_loop`.
    unsafe {
        (&raw mut (*registers).rip).write_volatile(rip);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
    }
}
