// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's PCI driver (docs/hvdrv.md, "hv-ctl"; docs/architecture/hv-ctl.md): hvdrv binds the
//! virtual function through which hv interrupts the root, maps its BAR0 where it sits, and turns
//! on its memory decoding and bus mastering, without which hv keeps every message pending. It
//! allocates an MSI-X vector for each root CPU, entry k aimed at CPU k, whose handler wakes the
//! halted VPs whose threads went to sleep on CPU k.

use core::ptr;

use kernel::{
    bindings, c_str, cpu,
    cpumask::CpumaskVar,
    device::{Bound, Core, Device},
    devres::Devres,
    driver,
    error::to_result,
    irq::{self, IrqReturn},
    pci,
    prelude::*,
    sync::aref::ARef,
};

use crate::{hv_abi::hvctl, run};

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

/// A bound hv-ctl. Its fields drop in order: BAR0's mapping, then the rest.
#[pin_data]
pub(crate) struct HvCtl {
    /// BAR0, which holds the MSI-X table and the pending bit array.
    #[pin]
    bar: Devres<pci::Bar<BAR0_SIZE>>,
    live: Live,
}

/// hv-ctl's interrupts and its enablement, in one value, so that they drop in their fields' order
/// wherever the probe fails: the handlers, then the vectors that they handle, then the device's
/// enablement.
struct Live {
    /// Entry k's handler, for each entry that has a vector.
    _handlers: KVec<Pin<KBox<irq::Registration<Entry>>>>,
    vectors: Vectors,
    _enabled: Enabled,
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
        // Each step's guard undoes it if a later one fails, in the reverse order: the handlers go
        // before the vectors.
        let enabled = Enabled::new(pdev)?;
        let vectors = Vectors::new(pdev)?;
        let handlers = vectors.handle(pdev)?;
        let live = Live {
            _handlers: handlers,
            vectors,
            _enabled: enabled,
        };
        let this = KBox::try_pin_init(
            try_pin_init!(Self {
                bar <- pdev.iomap_region_sized::<BAR0_SIZE>(0, c_str!("hvdrv")),
                live,
            }),
            GFP_KERNEL,
        )?;
        dev_info!(
            pdev.as_ref(),
            "hv-ctl: BAR0 at {:#x}, memory decoding and bus mastering on\n",
            pdev.resource_start(0)?,
        );
        dev_info!(
            pdev.as_ref(),
            "hv-ctl: {} MSI-X vectors, entry k aimed at CPU k\n",
            this.live.vectors.count,
        );
        Ok(this)
    }
}

/// Entry k's handler, which wakes the halted VPs whose threads went to sleep on CPU k, on whichever
/// CPU it runs: Linux moves the vector elsewhere while CPU k is offline (hv-ctl.md, "Delivery").
struct Entry {
    cpu: u32,
}

impl irq::Handler for Entry {
    fn handle(&self, _device: &Device<Bound>) -> IrqReturn {
        run::wake_sleepers(self.cpu);
        IrqReturn::Handled
    }
}

/// hv-ctl's MSI-X vectors: one for each of the first `count` entries, as many as the table has or
/// Linux has CPU IDs, if fewer. Dropping frees them, which the handlers must be gone for.
struct Vectors {
    pdev: ARef<pci::Device>,
    count: u32,
}

impl Vectors {
    /// Allocates the vectors, without Linux's affinity management, so that Linux moves a vector
    /// to another CPU, rather than shuts it down, when its CPU goes offline (hv-ctl.md,
    /// "Delivery").
    fn new(pdev: &pci::Device<Core>) -> Result<Self> {
        // SAFETY: `pdev` is valid, and bound to this driver while it probes.
        let entries = unsafe { bindings::pci_msix_vec_count(raw(pdev)) };
        to_result(entries)?;
        let count = entries.unsigned_abs().min(cpu::nr_cpu_ids());
        if count < cpu::nr_cpu_ids() {
            dev_warn!(
                pdev.as_ref(),
                "hv-ctl has {count} MSI-X entries, for {} CPU IDs\n",
                cpu::nr_cpu_ids(),
            );
        }
        // SAFETY: As above. `drop` frees the vectors, once.
        let allocated = unsafe {
            bindings::pci_alloc_irq_vectors(raw(pdev), count, count, bindings::PCI_IRQ_MSIX)
        };
        to_result(allocated)?;
        Ok(Self {
            pdev: pdev.into(),
            count,
        })
    }

    /// Aims each entry's vector at its CPU, and requests its handler.
    fn handle(
        &self,
        pdev: &pci::Device<Core>,
    ) -> Result<KVec<Pin<KBox<irq::Registration<Entry>>>>> {
        let mut handlers = KVec::with_capacity(self.count as usize, GFP_KERNEL)?;
        for k in 0..self.count {
            // Before the vector starts, so that its first message goes to CPU k too.
            aim(pdev, k)?;
            let handler = pdev.request_irq(
                k,
                irq::Flags::TRIGGER_NONE,
                c_str!("hvdrv"),
                try_init!(Entry { cpu: k }),
            )?;
            handlers.push(KBox::pin_init(handler, GFP_KERNEL)?, GFP_KERNEL)?;
        }
        Ok(handlers)
    }
}

impl Drop for Vectors {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the vectors, which this frees once, after their handlers.
        unsafe { bindings::pci_free_irq_vectors(raw(&self.pdev)) };
    }
}

/// Aims entry `k`'s vector at CPU `k`. Linux keeps the vector where it is if the CPU is offline,
/// and the handler doesn't depend on its CPU, so that only warns.
fn aim(pdev: &pci::Device<Core>, k: u32) -> Result {
    let irq = pdev.irq_vector(k)?.irq();
    let mut cpus = CpumaskVar::new_zero(GFP_KERNEL)?;
    cpus.set(cpu::CpuId::from_u32(k).ok_or(EINVAL)?);
    // SAFETY: `irq` is this driver's vector, and `cpus` is a valid mask, which Linux copies.
    let aimed = unsafe { bindings::irq_set_affinity(irq, cpus.as_raw()) };
    if let Err(e) = to_result(aimed) {
        dev_warn!(
            pdev.as_ref(),
            "hv-ctl can't aim entry {k} at CPU {k}: {e:?}\n"
        );
    }
    Ok(())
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
