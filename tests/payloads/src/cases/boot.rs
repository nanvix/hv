// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The boot: what the loader handed over. hv's root loader follows the Linux boot protocol
//! (docs/PLAN.md section 4.2), so under hv these checks hold it to the state that the protocol and
//! hv promise: a canonical memory map, the payload and its boot information in RAM, and the entry
//! state.

use crate::boot::{self, Protocol, Region, linux};
use crate::harness::Harness;

/// RFLAGS.IF.
const INTERRUPTS: u64 = 1 << 9;
/// The Linux boot protocol's `__BOOT_CS` and `__BOOT_DS` selectors.
const BOOT_CS: u16 = 0x10;
const BOOT_DS: u16 = 0x18;
const MIB: u64 = 1 << 20;

pub fn run(h: &mut Harness) {
    let boot = h.boot();
    let regions = boot.memory.regions();
    h.check("the memory map has regions", !regions.is_empty());
    h.check("no region is empty", regions.iter().all(|r| r.size > 0));
    h.check(
        "no region wraps past 2^64",
        regions.iter().all(|r| r.base.checked_add(r.size).is_some()),
    );
    h.check_under_hv("the regions are sorted and disjoint", || {
        regions.windows(2).all(|pair| pair[0].end() <= pair[1].base)
    });
    h.check(
        "there's RAM below 1 MiB",
        regions.iter().any(|r| r.is_ram() && r.base < MIB),
    );
    let (base, size) = (boot::image_base(), boot::image_size());
    h.check("the payload lies in RAM", in_ram(regions, base, size));
    h.check(
        "the boot information lies in RAM",
        in_ram(regions, boot.address, boot.size),
    );
    // A command line's NUL, which the parser reads too, must lie in RAM with it.
    let cmdline = (boot.cmdline.as_ptr() as u64, boot.cmdline.len() as u64 + 1);
    h.check(
        "the command line lies in RAM",
        boot.cmdline.is_empty() || in_ram(regions, cmdline.0, cmdline.1),
    );
    if boot.protocol == Protocol::Linux {
        // Linux ignores an e820 table of fewer than two entries (append_e820_table()), and
        // guesses the memory size instead.
        h.check("the e820 table has two entries or more", regions.len() >= 2);
        let entry = linux::entry();
        h.check(
            "the loader entered with CS = __BOOT_CS",
            entry.cs == BOOT_CS,
        );
        h.check(
            "the loader entered with DS, ES, and SS = __BOOT_DS",
            [entry.ds, entry.es, entry.ss] == [BOOT_DS; 3],
        );
        h.check(
            "the loader entered with interrupts off",
            entry.rflags & INTERRUPTS == 0,
        );
        // The entry code moves an image that's off its alignment, which would hide that hv put it
        // there.
        h.check_under_hv("the payload runs where the loader put it", || {
            entry.image == base
        });
    } else {
        h.skip("the Linux entry state", "booted through PVH");
    }
}

/// Whether a RAM region holds all of `[base, base + size)`.
fn in_ram(regions: &[Region], base: u64, size: u64) -> bool {
    regions.iter().any(|r| r.is_ram() && r.holds(base, size))
}
