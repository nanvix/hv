// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware-loop probe: a program of the root's on the processors that don't run hv yet. The
//! firmware leaves them in a loop, in reserved memory, which the root and its devices can write
//! (docs/architecture/boot.md, "Starting hv's CPUs"). The probe writes a program over the loop, as
//! they could, and checks that every other processor runs it, and that none does after hv's INIT.
//!
//! It knows EDK2's loop of MONITOR and MWAIT, which QEMU's TCG never stops in: a processor there
//! goes on from MWAIT by itself. Where the CPU has no MWAIT, as under KVM, EDK2 halts the processors
//! instead, and the probe finds no loop.

use core::arch::global_asm;
use core::slice;
use core::sync::atomic::{AtomicU8, AtomicU32, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_boot::map::{FirmwareKind, Kind};
use hv_boot::regions::Region;

use crate::log::{error, info};
use crate::{memory, percpu, stop, tsc};

// The program, which runs wherever it lies: over and over, it sets the bit of its processor's APIC
// ID, which is below 32 in the scenario, in the doubleword at its end.
global_asm!(
    ".pushsection .rodata.hv_root_program, \"a\"",
    ".balign 4",
    ".global hv_root_program",
    "hv_root_program:",
    "mov eax, 1",
    "cpuid",
    "shr ebx, 24",
    "2:",
    "lock bts dword ptr [rip + 3f], ebx",
    "pause",
    "jmp 2b",
    ".balign 4",
    "3:",
    ".long 0",
    ".global hv_root_program_end",
    "hv_root_program_end:",
    ".popsection",
);

unsafe extern "C" {
    static hv_root_program: u8;
    static hv_root_program_end: u8;
}

/// MONITOR, and MWAIT with the short jump back to the loop's start, which follow it within
/// `LOOP` bytes.
const MONITOR: [u8; 3] = [0x0f, 0x01, 0xc8];
const MWAIT_JMP: [u8; 4] = [0x0f, 0x01, 0xc9, 0xeb];
const LOOP: usize = 24;

/// Where the program goes in the loop's page: the loop starts the page and is far shorter, and the
/// firmware leaves the rest unused.
const PROGRAM: u64 = 0x800;

/// How long each look at the program takes, in microseconds, and how many looks there are at most,
/// since an emulator's processors may be late on a busy host. For the same reason, the program has
/// stopped only once `QUIET` looks in a row don't see it.
const LOOK_US: u64 = 500_000;
const LOOKS: u32 = 20;
const QUIET: u32 = 4;

/// The program, which every other processor runs.
pub struct Planted {
    /// The physical address of the doubleword in which each sets its bit.
    ran: u64,
}

/// Writes the program over the firmware's loop, which it finds in the reserved ones among
/// `regions`, below the end of RAM, and waits until every other processor runs it. Stops hv if
/// there's no such loop, or a processor doesn't. It works on the entry identity map.
pub fn plant(regions: &[Region]) -> Planted {
    let ram_end = (regions.iter())
        .filter(|region| region.kind == Kind::Ram)
        .map(|region| region.start + region.pages)
        .max()
        .unwrap_or(0);
    let jump = (regions.iter())
        .filter(|region| region.kind == Kind::Firmware(FirmwareKind::Reserved))
        .filter(|region| region.start < ram_end)
        .find_map(|region| {
            let base = region.start * PAGE_SIZE;
            // SAFETY: test hook: the region is RAM, which the entry identity map reaches, and only
            // the firmware's loop runs there, which writes nothing.
            let bytes = unsafe {
                slice::from_raw_parts(memory::virt(base), (region.pages * PAGE_SIZE) as usize)
            };
            Some(base + find(bytes)? as u64)
        });
    let Some(jump) = jump else {
        stop::fatal(|| error!("test-firmware-loop: no loop of the firmware's in reserved memory"));
    };
    let planted = write(jump);
    let others = percpu::cpus().len() as u32 - 1;
    if !(0..LOOKS).any(|_| planted.runs().count_ones() == others) {
        stop::fatal(|| error!("test-firmware-loop: the root's program doesn't run on every CPU"));
    }
    info!("test-firmware-loop: the root's program runs on {others} processors outside hv");
    planted
}

/// The offset in `bytes` of the short jump that ends the firmware's loop.
fn find(bytes: &[u8]) -> Option<usize> {
    let mwait = (LOOP..bytes.len()).find(|&at| {
        bytes[at..].starts_with(&MWAIT_JMP)
            && (bytes[at - LOOP..at].windows(MONITOR.len())).any(|window| window == MONITOR)
    })?;
    Some(mwait + MWAIT_JMP.len() - 1)
}

/// Writes the program over the loop that the short jump at the physical address `jump` ends.
fn write(jump: u64) -> Planted {
    let program = (jump & !(PAGE_SIZE - 1)) + PROGRAM;
    let start = &raw const hv_root_program;
    let len = &raw const hv_root_program_end as usize - start as usize;
    // Behind the loop's jump goes a near jump to the program, with a distance of 32 bits.
    let next = jump + 2;
    let distance = (program - (next + 5)) as u32;
    // SAFETY: test hook: all of it lies in the loop's page, which the entry identity map reaches.
    // The processors in the loop don't reach the program or the near jump until the last write,
    // of one byte, which has the loop's jump lead to the near jump, right behind it.
    unsafe {
        memory::virt(program).copy_from_nonoverlapping(start, len);
        memory::virt(next).write(0xe9);
        (memory::virt(next + 1).cast::<u32>()).write_unaligned(distance);
        AtomicU8::from_ptr(memory::virt(jump + 1)).store(0, Ordering::SeqCst);
    }
    Planted {
        ran: program + len as u64 - 4,
    }
}

impl Planted {
    /// The APIC IDs, as bits, of the processors that run the program now.
    fn runs(&self) -> u32 {
        // SAFETY: test hook: the entry identity map reaches the doubleword, whose address is a
        // multiple of 4, and the program writes it with a locked instruction alone.
        let ran = unsafe { AtomicU32::from_ptr(memory::virt(self.ran).cast()) };
        ran.store(0, Ordering::SeqCst);
        tsc::delay(LOOK_US);
        ran.load(Ordering::SeqCst)
    }

    /// Stops hv unless the program has stopped on every processor.
    pub fn check_stopped(&self) {
        let mut quiet = 0;
        let stopped = (0..LOOKS).any(|_| {
            quiet = if self.runs() == 0 { quiet + 1 } else { 0 };
            quiet == QUIET
        });
        if !stopped {
            stop::fatal(|| {
                error!("test-firmware-loop: the root's program runs on after hv's INIT")
            });
        }
        info!("test-firmware-loop: after hv's INIT, the root's program runs on none");
    }
}
