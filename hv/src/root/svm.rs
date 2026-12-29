// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's statics and control blocks under SVM (`Svm`'s `RootBackend`): what the root's vCPUs
//! share, with the root's permission maps, which the bootstrap processor fills once (`filter`), and
//! each CPU's root VMCB, a page of hv's image that the CPU's root vCPU alone uses (`block`).

use hv_partition::root::cr::{cr0_owned, cr4_owned};
use hv_svm::block::{Block, GuestBits};
use hv_svm::filter::{Filter, Maps};
use hv_svm::processor::Runner;
use hv_svm::vmcb::Vmcb;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::Reg;
use vstd::prelude::Tracked;

use super::{Record, Shared, VPID, policy};
use crate::backend::{RootBackend, Svm};
use crate::percpu::{self, MAX_CPUS};
use crate::svm::Wiring;
use crate::{mitigation, vmx};

/// What the root's vCPUs share under SVM (`Svm::root_shared`).
pub(crate) static SHARED: Shared<Filter> = Shared::new();

/// The root's permission maps under SVM, which the bootstrap processor fills once (`filter`).
static mut MAPS: Maps = Maps {
    io: [0; 1536],
    msr: [0; 1024],
};

/// The root vCPUs' VMCBs, by CPU index.
// SAFETY: a VMCB is integers, for which zero is a value.
static mut VMCBS: [Vmcb; MAX_CPUS] = unsafe { core::mem::zeroed() };

/// IA32_PAT's value at power-on, which INIT leaves as it is, and which VMX's root VMCS starts with.
const PAT_RESET: u64 = 0x0007_0406_0007_0406;

/// IA32_EFER.SVME, which no guest's view of EFER has (`GuestBits`).
const EFER_SVME: u64 = 1 << 12;

/// GuestSpecCtrl (Fn8000_000A_EDX[20]): the processor virtualizes IA32_SPEC_CTRL in the VMCB.
const SPEC_CTRL_VIRT: u32 = 1 << 20;

/// SVM's `RootBackend::root_filter`: fills the root's permission maps with `policy`'s accesses
/// that exit, and returns the filter over them, which intercepts IA32_EFER and the MSRPM's third
/// range, C001_0000h to C001_1FFFh, as well (`Maps::fill`).
///
/// # Safety
///
/// Only the call to `root::share` that claimed what the root's vCPUs share calls this, once, before
/// it publishes the filter, with the root's policy, which has the root's writes of the x2APIC ICR
/// exit.
pub(crate) unsafe fn filter<P: FilterPolicy>(policy: &P) -> Filter {
    let maps = &raw mut MAPS;
    // SAFETY: as the caller guarantees, no CPU reads the maps before the filter is published, and
    // they never change afterwards. They're 4-KByte aligned in hv's image, at the physical address
    // that BootInfo's image location gives, as `Filter::new` requires. `policy`, the root's, has
    // the root's writes of the x2APIC ICR exit (hv-partition's `root::msr`, whose table sends them
    // to hv, `Icr`), so the filled MSRPM intercepts them (`Maps::fill`), as `Filter::new` requires
    // too. Trusted premise (`Filter::new`): hv labels the MSRPM's frames as frames of its guests'
    // filters.
    unsafe {
        let efer = (*maps).fill(policy);
        Filter::new(&*maps, vmx::physical(maps as u64), efer)
    }
}

/// The root vCPU's VMCB on the CPU with index `index` (SVM's `RootBackend::root_block`), whose
/// processor is `runner`: in the CPU's VMCB page, with the root's filter, the exits that the root
/// needs (NMIs, which are hv's kicks; PAUSE under another hypervisor; and those that every VMCB
/// sets, machine checks among them), hv's CR0 and CR4 bits, the root's NPT with the root's VP tag,
/// and IA32_PAT's power-on value. The root may set the IA32_SPEC_CTRL bits that the CPU has, and
/// the EFER bits that SVM discovery supplies, but SVME. A #DF of the root's stays the root's.
/// T3's SVM intercepts come from `Block::new` and the filter: every VMCB intercepts physical
/// INITs, VMMCALL, the other SVM instructions, and INVLPGB where the CPU has it (hv-svm's
/// `intercepts`, `ALWAYS3` and `ALWAYS4`), and the MSRPM IA32_EFER and C001_0000h to C001_1FFFh
/// whatever the root's policy says (`Maps::fill`). T5's are the NMI intercept, and the MSRPM's
/// intercept of the root's writes of the x2APIC ICR, which the root's policy has exit (`filter`).
/// The root's NPT is no child's, so the block isn't one either.
pub(crate) fn block(index: usize, runner: &mut Runner<Wiring>, record: &Record<Filter>) -> Block {
    let vmcbs = &raw mut VMCBS;
    // SAFETY: only this CPU uses its VMCB page, which no block used before this one.
    let vmcb = unsafe { &raw mut (*vmcbs)[index] };
    let pa = vmx::physical(vmcb as u64);
    let svm = runner.svm_caps().svm();
    let bits = GuestBits {
        spec_ctrl: mitigation::spec_ctrl_bits(index),
        // The root's CPUID view shows the features of these bits, and hides those of the others but
        // LMSLE's (hv-partition's tests/root_amd_features.rs).
        efer: svm.efer_supported & !EFER_SVME,
    };
    let virtualized = svm.features & SPEC_CTRL_VIRT != 0;
    // The page is zeros, as a frame of zeros is the form that `Block::new` takes, and hv reaches it
    // at its linear address, through which only this block accesses it from now on. Trusted
    // premise (`Handle::claim`, through `Block::new`): the page, in hv's image, never holds a frame
    // of hv's guests' tables.
    let mut block = Block::new(
        pa,
        vmcb,
        Tracked::assume_new(),
        percpu::handle(),
        &record.filter,
        false,
        virtualized,
        bits,
    );
    let caps = record.caps;
    block.set_intercepts(Intercepts {
        nmi: true,
        pause: caps.forced.pause || (record.pause_exits && caps.available.pause),
        ..caps.forced
    });
    block.set_cr_ownership(cr0_owned(0), cr4_owned(policy::hide_cet(Svm::VENDOR)));
    block.set_translation(record.tables, VPID);
    block.set_reg(Reg::Pat, PAT_RESET);
    block
}
