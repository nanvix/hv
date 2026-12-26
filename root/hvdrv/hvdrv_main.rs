// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv: hv's driver in the root partition's kernel (docs/hvdrv.md). It finds hv through hv's
//! CPUID discovery leaves, and under hv it registers `/dev/hv` and hv-ctl's PCI driver; without
//! hv, it says so, and the module stays loaded without either.

use kernel::{
    c_str,
    ioctl::{_IOR, _IOW, _IOWR},
    prelude::*,
};

// hvdrv builds hv-abi with the kernel's rustc (docs/PLAN.md §4.8): its crate root becomes a module,
// whose `#![no_std]` means nothing here, and hvdrv uses only some of its items. The same goes for
// the interface that it shares with libhv.
#[allow(dead_code, unreachable_pub, unused_attributes)]
#[path = "../../crates/hv-abi/src/lib.rs"]
mod hv_abi;
#[allow(dead_code, unreachable_pub, unused_attributes)]
#[path = "uapi/src/lib.rs"]
mod uapi;

// hvdrv's test build replaces the instructions that reach hv with a fake hv (docs/hvdrv.md,
// "Testing").
#[cfg_attr(hvdrv_fake, path = "tests/fake_hv.rs")]
mod cpu;

mod beat;
mod bytes;
mod cookies;
mod cores;
mod deposits;
mod device;
mod discovery;
mod halt;
mod helpers;
mod hvctl;
mod hypercall;
mod memory;
mod partition;
mod passthrough;
mod retry;
mod run;
mod smt;
mod state;
mod vp;

module! {
    type: HvDrv,
    name: "hvdrv",
    authors: ["The Maintainers of Nanvix"],
    description: "hv's root partition driver",
    license: "Dual MIT/GPL",
}

// The fields drop in order: hv-ctl's driver, then `/dev/hv`.
struct HvDrv {
    _hvctl: Option<Pin<KBox<hvctl::Registration>>>,
    _device: Option<Pin<KBox<device::Device>>>,
}

impl kernel::Module for HvDrv {
    fn init(module: &'static ThisModule) -> Result<Self> {
        cpu::choose_hypercall();
        match discovery::probe() {
            Ok(hv) => {
                pr_info!("found hv: {hv}\n");
                let device = KBox::pin_init(device::Device::register(hv), GFP_KERNEL)?;
                let hvctl = hvctl::Registration::new(c_str!("hvdrv"), module);
                Ok(Self {
                    _hvctl: Some(KBox::pin_init(hvctl, GFP_KERNEL)?),
                    _device: Some(device),
                })
            }
            Err(absent) => {
                pr_info!("hv isn't running, so there's no /dev/hv: {absent}\n");
                Ok(Self {
                    _hvctl: None,
                    _device: None,
                })
            }
        }
    }
}

// The interface's plain-Rust ioctl numbers are the kernel's encodings.
const _: () = {
    let ty = uapi::IOCTL_TYPE;
    assert!(uapi::GET_INFO == _IOR::<uapi::Info>(ty, 0x00));
    assert!(uapi::CREATE_PARTITION == _IOWR::<uapi::CreatePartition>(ty, 0x01));
    assert!(uapi::DELETE_PARTITION == _IOW::<u64>(ty, 0x02));
    assert!(uapi::FINALIZE_PARTITION == _IOWR::<uapi::Partition>(ty, 0x03));
    assert!(uapi::MAP_GPA == _IOWR::<uapi::MapGpa>(ty, 0x04));
    assert!(uapi::UNMAP_GPA == _IOWR::<uapi::UnmapGpa>(ty, 0x05));
    assert!(uapi::CREATE_VP == _IOWR::<uapi::CreateVp>(ty, 0x06));
    assert!(uapi::DELETE_VP == _IOWR::<uapi::Vp>(ty, 0x07));
    assert!(uapi::RUN_VP == _IOWR::<uapi::Vp>(ty, 0x08));
    assert!(uapi::GET_VP_STATE == _IOWR::<uapi::VpState>(ty, 0x09));
    assert!(uapi::SET_VP_STATE == _IOWR::<uapi::VpState>(ty, 0x0a));
    assert!(uapi::HVCALL == _IOWR::<uapi::Hvcall>(ty, 0x0b));
    assert!(uapi::GET_INFO_EX == _IOR::<uapi::InfoEx>(ty, 0x0c));
};
