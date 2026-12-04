// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test guest of the `root-smoke` scenario (feature `test-root`), which runs as the root until
//! the root kernel's loader does (`linux-direct-boot`): a real-mode program in a root page below
//! 1 MiB. The bootstrap processor's vCPU checks that its CPUID hides the hypervisor and VMX and
//! shows hv's discovery leaves, and loads XCR0 through XSETBV, which hv runs for it. Then it starts
//! every root AP as Linux does, with INIT, INIT de-assert, SIPI, and SIPI to all but itself through
//! the x2APIC ICR, which hv emulates. Each AP's vCPU starts at the program's page, notes its x2APIC
//! ID, counts itself in, and halts with interrupts off, as Linux leaves a CPU that it took offline.
//! Once all have, the bootstrap processor's vCPU brings each AP back as Linux's CPU hotplug does,
//! with INIT, INIT de-assert, SIPI, and SIPI to the AP's x2APIC ID, now with the vector of the
//! restart page, the page below the program's. Each AP's vCPU restarts there, checks that INIT
//! reset its registers, and counts itself in again. Once all have, the bootstrap processor's vCPU
//! ends the run through QEMU's isa-debug-exit with 0x20, or with 0x21 if a check failed.

use core::arch::global_asm;
use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_abi::discovery::SIGNATURE;
use hv_mm::table::{FrameTable, Owner};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};
use hv_vmx::block::Block;

use crate::log::{error, info};
use crate::percpu::{self, Role};
use crate::{memory, stop};

/// Where the program keeps its data in its page: the x2APIC IDs of the APs that started, as a
/// bitmap; the APs' count at the start and at the restart (words); the count to wait for (a
/// word); and the SIPI vectors of the program's page and of the restart page (doublewords).
const IDS: u64 = 0x7c0;
const COUNT: u64 = 0x7f0;
const RESTARTED: u64 = 0x7f2;
const EXPECTED: u64 = 0x7f4;
const VECTOR: u64 = 0x7f8;
const RESTART: u64 = 0x7fc;

/// The bits of the ID bitmap: an AP with a larger x2APIC ID fails the run.
const IDS_BITS: u32 = 256;

/// What an AP's vCPU leaves in EBX when it halts, and INIT clears.
const MARKER: u32 = 0x5a5a_5a5a;

/// Where the bootstrap processor's vCPU starts in the page. The APs' start at its first byte.
const BSP_ENTRY: u64 = 0x100;

/// The frames that a SIPI's vector can name, below the EBDA: the program's page is one of them.
const SIPI_FRAMES: u64 = 0xa0;

global_asm!(
    ".pushsection .rodata.hv_root_smoke, \"a\"",
    ".balign 256",
    ".global hv_root_smoke_start",
    "hv_root_smoke_start:",
    ".code16",
    // An AP's vCPU starts here: it notes its x2APIC ID, counts itself in, and halts with
    // interrupts off, with the marker in EBX.
    "cli",
    "mov ax, cs",
    "mov ds, ax",
    "mov ecx, {x2apic_id}",
    "rdmsr",
    "cmp eax, {ids_bits}",
    "jae 6f",
    "lock bts dword ptr [{ids}], eax",
    "mov ebx, {marker}",
    "lock inc word ptr [{count}]",
    "2:",
    "hlt",
    "jmp 2b",
    "6:",
    "mov al, {fail}",
    "out {exit}, al",
    "jmp 2b",
    // The bootstrap processor's vCPU starts here, at BSP_ENTRY.
    ".balign 256",
    "cli",
    "mov ax, cs",
    "mov ds, ax",
    "mov eax, 1",
    "cpuid",
    "test ecx, {hidden}",
    "jnz 4f",
    // Where CPUID enumerates XSAVE, it loads XCR0 with x87 and SSE state, through hv.
    "test ecx, {xsave}",
    "jz 1f",
    "mov eax, cr4",
    "or eax, {osxsave}",
    "mov cr4, eax",
    "xor ecx, ecx",
    "xor edx, edx",
    "mov eax, 3",
    "xsetbv",
    "1:",
    "mov eax, {vendor}",
    "cpuid",
    "cmp ebx, {signature}",
    "jne 4f",
    "mov ecx, {icr}",
    "xor edx, edx",
    "mov eax, {init}",
    "wrmsr",
    "mov eax, {deassert}",
    "wrmsr",
    "mov eax, dword ptr [{vector}]",
    "or eax, {startup}",
    "wrmsr",
    "wrmsr",
    "3:",
    "pause",
    "mov ax, word ptr [{expected}]",
    "cmp word ptr [{count}], ax",
    "jne 3b",
    // Then it brings each AP back as Linux's CPU hotplug does, at the restart page: INIT, INIT
    // de-assert, SIPI, and SIPI to the AP's x2APIC ID, in EDX.
    "mov ecx, {icr}",
    "xor esi, esi",
    "7:",
    "bt dword ptr [{ids}], esi",
    "jnc 8f",
    "mov edx, esi",
    "mov eax, {init_one}",
    "wrmsr",
    "mov eax, {deassert_one}",
    "wrmsr",
    "mov eax, dword ptr [{restart}]",
    "or eax, {startup_one}",
    "wrmsr",
    "wrmsr",
    "8:",
    "inc esi",
    "cmp esi, {ids_bits}",
    "jb 7b",
    "9:",
    "pause",
    "mov ax, word ptr [{expected}]",
    "cmp word ptr [{restarted}], ax",
    "jne 9b",
    "mov al, {pass}",
    "out {exit}, al",
    "5:",
    "hlt",
    "jmp 5b",
    "4:",
    "mov al, {fail}",
    "out {exit}, al",
    "jmp 5b",
    ".global hv_root_smoke_end",
    "hv_root_smoke_end:",
    // An AP's vCPU restarts here, in the restart page: it checks that INIT cleared EBX and left the
    // processor's signature in EDX, counts itself in again, in the program's page above, and
    // halts.
    ".global hv_root_smoke_restart_start",
    "hv_root_smoke_restart_start:",
    "cli",
    "test ebx, ebx",
    "jnz 4f",
    "mov esi, edx",
    "mov eax, 1",
    "cpuid",
    "cmp eax, esi",
    "jne 4f",
    "mov ax, cs",
    "add ax, {page}",
    "mov ds, ax",
    "lock inc word ptr [{restarted}]",
    "2:",
    "hlt",
    "jmp 2b",
    "4:",
    "mov al, {fail}",
    "out {exit}, al",
    "jmp 2b",
    ".global hv_root_smoke_restart_end",
    "hv_root_smoke_restart_end:",
    ".code64",
    ".popsection",
    count = const COUNT,
    restarted = const RESTARTED,
    expected = const EXPECTED,
    vector = const VECTOR,
    restart = const RESTART,
    ids = const IDS,
    ids_bits = const IDS_BITS,
    marker = const MARKER,
    // The segment of a real-mode page.
    page = const PAGE_SIZE >> 4,
    // CPUID.01H:ECX's hypervisor (bit 31) and VMX (bit 5) bits, which hv hides.
    hidden = const (1u32 << 31) | (1 << 5),
    // CPUID.01H:ECX's XSAVE (bit 26), and CR4.OSXSAVE.
    xsave = const 1u32 << 26,
    osxsave = const 1u32 << 18,
    vendor = const hv_abi::discovery::LEAF_VENDOR,
    signature = const SIGNATURE[0],
    x2apic_id = const 0x802,
    icr = const 0x830,
    // Linux's INIT, INIT de-assert, and STARTUP, to all but the sender (ICR bits 19:18).
    init = const 0xc_c500,
    deassert = const 0xc_8500,
    startup = const 0xc_0600,
    // The same to the APIC whose ID the ICR's upper half names, as Linux brings a CPU back.
    init_one = const 0xc500,
    deassert_one = const 0x8500,
    startup_one = const 0x600,
    exit = const 0xf4,
    pass = const 0x20,
    fail = const 0x21,
);

unsafe extern "C" {
    /// The program, and the code of its restart page, from the assembly above.
    static hv_root_smoke_start: u8;
    static hv_root_smoke_end: u8;
    static hv_root_smoke_restart_start: u8;
    static hv_root_smoke_restart_end: u8;
}

/// The frame of the program's page (`reserve`). The restart page is the frame below it.
static PAGE: AtomicU64 = AtomicU64::new(0);

/// Picks the program's page in hv's frame `table` at boot: the highest root frame that a SIPI can
/// name, above the real-mode interrupt vectors, whose frame below, the restart page, is root RAM
/// too.
pub fn reserve(table: &FrameTable) {
    let frames = table.frames().min(SIPI_FRAMES);
    let root = |f| table.owner(f) == Owner::Root;
    match (2..frames).rev().find(|&f| root(f) && root(f - 1)) {
        Some(frame) => PAGE.store(frame, Ordering::Relaxed),
        None => stop::fatal(|| error!("root-smoke: no two root pages below 1 MiB")),
    }
}

/// Writes the program into its page and the restart code into the restart page, with the number
/// of root APs to wait for, and starts the bootstrap processor's vCPU in the program's page, in
/// real mode.
pub fn start(block: &mut Block) {
    let frame = PAGE.load(Ordering::Relaxed);
    let base = frame * PAGE_SIZE;
    let restart = base - PAGE_SIZE;
    let start = &raw const hv_root_smoke_start;
    let len = &raw const hv_root_smoke_end as usize - start as usize;
    let restart_start = &raw const hv_root_smoke_restart_start;
    let restart_len = &raw const hv_root_smoke_restart_end as usize - restart_start as usize;
    let aps = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.index != 0 && cpu.role == Role::Root)
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
        .count();
    // SAFETY: both pages are root RAM, which the root doesn't run in yet and hv's direct map maps,
    // and the program ends below its data.
    unsafe {
        ptr::copy_nonoverlapping(restart_start, memory::virt(restart), restart_len);
        let page = memory::virt(base);
        ptr::copy_nonoverlapping(start, page, len);
        ptr::write_bytes(page.add(IDS as usize), 0, IDS_BITS as usize / 8);
        page.add(COUNT as usize).cast::<u16>().write_volatile(0);
        page.add(RESTARTED as usize).cast::<u16>().write_volatile(0);
        page.add(EXPECTED as usize)
            .cast::<u16>()
            .write_volatile(aps as u16);
        page.add(VECTOR as usize)
            .cast::<u32>()
            .write_volatile(frame as u32);
        page.add(RESTART as usize)
            .cast::<u32>()
            .write_volatile(frame as u32 - 1);
    }
    block.set_reg(Reg::Selector(Segment::Cs), frame << 8);
    block.set_reg(Reg::Base(Segment::Cs), base);
    block.set_reg(Reg::Rip, BSP_ENTRY);
    info!("root-smoke: the program at {base:#x} waits for {aps} APs");
    info!("root-smoke: the restart page at {restart:#x}");
}
