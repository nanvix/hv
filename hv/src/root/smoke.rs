// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test guest of the `root-smoke` scenario (feature `test-root`), which runs as the root until
//! the root kernel's loader does (`linux-direct-boot`): a real-mode program in a root page below
//! 1 MiB. The bootstrap processor's vCPU checks that its CPUID hides the hypervisor and VMX and
//! shows hv's discovery leaves, and loads XCR0 through XSETBV, which hv runs for it. Then it starts
//! every root AP as Linux does, with INIT, INIT de-assert, SIPI, and SIPI to all but itself through
//! the x2APIC ICR, which hv emulates. Each AP's vCPU starts at the program's page, counts itself
//! in, and halts. Once all have, the bootstrap processor's vCPU ends the run through QEMU's
//! isa-debug-exit with 0x20, or with 0x21 if a check failed.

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

/// Where the program keeps its data in its page: the APs' count (a word), the count to wait for
/// (a word), and the SIPI vector (a doubleword).
const COUNT: u64 = 0x7f0;
const EXPECTED: u64 = 0x7f4;
const VECTOR: u64 = 0x7f8;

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
    // An AP's vCPU starts here: it counts itself in, and halts.
    "cli",
    "mov ax, cs",
    "mov ds, ax",
    "lock inc word ptr [{count}]",
    "2:",
    "hlt",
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
    ".code64",
    ".popsection",
    count = const COUNT,
    expected = const EXPECTED,
    vector = const VECTOR,
    // CPUID.01H:ECX's hypervisor (bit 31) and VMX (bit 5) bits, which hv hides.
    hidden = const (1u32 << 31) | (1 << 5),
    // CPUID.01H:ECX's XSAVE (bit 26), and CR4.OSXSAVE.
    xsave = const 1u32 << 26,
    osxsave = const 1u32 << 18,
    vendor = const hv_abi::discovery::LEAF_VENDOR,
    signature = const SIGNATURE[0],
    icr = const 0x830,
    // Linux's INIT, INIT de-assert, and STARTUP, to all but the sender (ICR bits 19:18).
    init = const 0xc_c500,
    deassert = const 0xc_8500,
    startup = const 0xc_0600,
    exit = const 0xf4,
    pass = const 0x20,
    fail = const 0x21,
);

unsafe extern "C" {
    /// The program, from the assembly above.
    static hv_root_smoke_start: u8;
    static hv_root_smoke_end: u8;
}

/// The frame of the program's page (`reserve`).
static PAGE: AtomicU64 = AtomicU64::new(0);

/// Picks the program's page in hv's frame `table` at boot: the highest root frame that a SIPI can
/// name, above the real-mode interrupt vectors.
pub fn reserve(table: &FrameTable) {
    let frames = table.frames().min(SIPI_FRAMES);
    match (1..frames).rev().find(|&f| table.owner(f) == Owner::Root) {
        Some(frame) => PAGE.store(frame, Ordering::Relaxed),
        None => stop::fatal(|| error!("root-smoke: no root page below 1 MiB")),
    }
}

/// Writes the program into its page, with the number of root APs to wait for, and starts the
/// bootstrap processor's vCPU there, in real mode.
pub fn start(block: &mut Block) {
    let frame = PAGE.load(Ordering::Relaxed);
    let base = frame * PAGE_SIZE;
    let start = &raw const hv_root_smoke_start;
    let len = &raw const hv_root_smoke_end as usize - start as usize;
    let aps = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.index != 0 && cpu.role == Role::Root)
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
        .count();
    // SAFETY: the page is root RAM, which the root doesn't run in yet and hv's direct map maps,
    // and the program ends below its data.
    unsafe {
        let page = memory::virt(base);
        ptr::copy_nonoverlapping(start, page, len);
        page.add(COUNT as usize).cast::<u16>().write_volatile(0);
        page.add(EXPECTED as usize)
            .cast::<u16>()
            .write_volatile(aps as u16);
        page.add(VECTOR as usize)
            .cast::<u32>()
            .write_volatile(frame as u32);
    }
    block.set_reg(Reg::Selector(Segment::Cs), frame << 8);
    block.set_reg(Reg::Base(Segment::Cs), base);
    block.set_reg(Reg::Rip, BSP_ENTRY);
    info!("root-smoke: the program at {base:#x} waits for {aps} APs");
}
