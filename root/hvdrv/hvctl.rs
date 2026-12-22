// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's PCI driver (docs/hvdrv.md, "hv-ctl"; docs/architecture/hv-ctl.md): hvdrv binds the
//! virtual function through which hv interrupts the root, maps its BAR0 where it sits, and turns
//! on its memory decoding and bus mastering, without which hv keeps every message pending.

use core::ptr;

use kernel::{
    bindings, c_str, device::Core, devres::Devres, driver, pci, prelude::*, sync::aref::ARef,
};

use crate::hv_abi::hvctl;

/// BAR0's size, which bounds the mapping's accesses at compile time.
const BAR0_SIZE: usize = hvctl::BAR0_SIZE as usize;

/// hv-ctl's PCI driver, which hvdrv registers under hv.
pub(crate) type Registration = driver::Registration<pci::Adapter<HvCtl>>;

// The kernel crate names a vendor only by its own constants: hv-abi's must be among them.
const _: () = assert!(pci::Vendor::MICROSOFT.as_raw() == hvctl::VENDOR_ID);

// 6.18's `DeviceId` can't match the vendor, the device, and the class in one entry, so the probe
// checks the class.
kernel::pci_device_table!(
    TABLE,
    MODULE_PCI_TABLE,
    <HvCtl as pci::Driver>::IdInfo,
    [(
        pci::DeviceId::from_id(pci::Vendor::MICROSOFT, hvctl::DEVICE_ID as u32),
        ()
    )]
);

/// A bound hv-ctl. Its fields drop in order: BAR0's mapping, then the device's enablement.
#[pin_data]
pub(crate) struct HvCtl {
    /// BAR0, which holds the MSI-X table and the pending bit array.
    #[pin]
    bar: Devres<pci::Bar<BAR0_SIZE>>,
    enabled: Enabled,
}

impl pci::Driver for HvCtl {
    type IdInfo = ();
    const ID_TABLE: pci::IdTable<Self::IdInfo> = &TABLE;

    fn probe(pdev: &pci::Device<Core>, _info: &Self::IdInfo) -> Result<Pin<KBox<Self>>> {
        let class = pdev.pci_class().as_raw();
        let revision = pdev.revision_id();
        if class != hvctl::CLASS || revision != hvctl::REVISION {
            dev_err!(
                pdev.as_ref(),
                "hv-ctl has class {class:06x}h and revision {revision:02x}h, not {:06x}h and {:02x}h\n",
                hvctl::CLASS,
                hvctl::REVISION,
            );
            return Err(ENODEV);
        }
        let this = KBox::try_pin_init(
            try_pin_init!(Self {
                enabled: Enabled::new(pdev)?,
                bar <- pdev.iomap_region_sized::<BAR0_SIZE>(0, c_str!("hvdrv")),
            }),
            GFP_KERNEL,
        )?;
        dev_info!(
            pdev.as_ref(),
            "hv-ctl: BAR0 at {:#x}, memory decoding and bus mastering on\n",
            pdev.resource_start(0)?,
        );
        Ok(this)
    }
}

/// hv-ctl's memory decoding and bus mastering. Dropping disables the device, which turns bus mastering
/// off; Linux leaves memory decoding on.
struct Enabled(ARef<pci::Device>);

impl Enabled {
    fn new(pdev: &pci::Device<Core>) -> Result<Self> {
        pdev.enable_device_mem()?;
        pdev.set_master();
        Ok(Self(pdev.into()))
    }
}

impl Drop for Enabled {
    fn drop(&mut self) {
        // SAFETY: `new` enabled the device, which this disables once, bus mastering included.
        unsafe { bindings::pci_disable_device(raw(&self.0)) };
    }
}

/// The kernel's `struct pci_dev` of `pdev`, which the kernel crate's `pci::Device` wraps
/// transparently.
fn raw(pdev: &pci::Device) -> *mut bindings::pci_dev {
    ptr::from_ref(pdev).cast::<bindings::pci_dev>().cast_mut()
}
