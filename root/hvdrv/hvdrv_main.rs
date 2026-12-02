// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv: hv's driver in the root partition's kernel (docs/hvdrv.md). It finds hv through hv's
//! CPUID discovery leaves; without hv, it says so and creates no `/dev/hv`.

use kernel::prelude::*;

// hvdrv builds hv-abi with the kernel's rustc (docs/PLAN.md §4.8): its crate root becomes a module,
// whose `#![no_std]` means nothing here, and hvdrv uses only some of its items.
#[allow(dead_code, unreachable_pub, unused_attributes)]
#[path = "../../crates/hv-abi/src/lib.rs"]
mod hv_abi;

mod discovery;

module! {
    type: HvDrv,
    name: "hvdrv",
    authors: ["The Maintainers of Nanvix"],
    description: "hv's root partition driver",
    license: "Dual MIT/GPL",
}

struct HvDrv;

impl kernel::Module for HvDrv {
    fn init(_module: &'static ThisModule) -> Result<Self> {
        match discovery::probe() {
            Ok(hv) => pr_info!("found hv: {hv}\n"),
            Err(absent) => pr_info!("hv isn't running, so there's no /dev/hv: {absent}\n"),
        }
        Ok(Self)
    }
}
