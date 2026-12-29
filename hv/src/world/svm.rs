// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What every child VP's control block shares under SVM (`Svm::Children`; svm-backend.md, item 4):
//! the children's permission maps, which the bootstrap processor fills once from the children's
//! filter, the exits that every CPU forces, and what each child's VMCB starts with: whether the
//! CPUs virtualize IA32_SPEC_CTRL, and the bits of IA32_SPEC_CTRL and IA32_EFER that a child may
//! set. `fresh` builds a child's VMCB on them, and hv-vp's verified `vps::child_block` the rest of
//! its control block, as under VMX.

use hv_svm::block::{Block, GuestBits};
use hv_svm::filter::{Filter, Maps};
use hv_svm::vmcb::Vmcb;
use hv_virt::caps::Intercepts;
use hv_vp::switch::ChildFilter;
use hv_vp::tags::LAST_VP_TAG;
use vstd::prelude::Tracked;

use crate::log::error;
use crate::{memory, mitigation, percpu, svm, vmx};

/// What every child VP's control block shares under SVM (`Svm::Children`): the children's filter
/// over their permission maps, the policy that the maps were filled from, which DispatchVp asks
/// which MSRs' accesses exit, the exits that every CPU forces, and what `fresh` gives each child's
/// VMCB.
pub struct Children {
    filter: Filter,
    exits: ChildFilter,
    forced: Intercepts,
    spec_ctrl_virtualized: bool,
    bits: GuestBits,
}

/// The children's permission maps under SVM, which the bootstrap processor fills once
/// (`children`).
static mut MAPS: Maps = Maps {
    io: [0; 1536],
    msr: [0; 1024],
};

/// The bits of IA32_EFER that a child may set, where the CPUs have them: SCE, LME, LMA, and NXE,
/// for the features that a child's CPUID offer can show (hv-abi's `LEAF_8000_0001_OFFERED`). The
/// offer hides the features of the others, LMSLE, FFXSR, TCE, MCOMMIT, INTWB, UAIE, and AIBRSE,
/// and SVME with SVM, so a child's WRMSR that sets one raises #GP, as on a CPU without the feature
/// (hv-svm's completion of EFER's accesses, against `Block::efer_bits`).
pub(crate) const CHILD_EFER: u64 = (1 << 0) | (1 << 8) | (1 << 10) | (1 << 11);

/// GuestSpecCtrl (Fn8000_000A_EDX[20]): the processor virtualizes IA32_SPEC_CTRL in the VMCB.
pub(crate) const SPEC_CTRL_VIRT: u32 = 1 << 20;

/// SVM's `Backend::children`: what the children's control blocks share, with the children's filter
/// `children`, from the bootstrap processor, which runs this before it runs the root, if the
/// bootstrap processor and the other CPUs run guests and allow the exits that a child needs beside
/// the ones that they force (`hv_vp::vps::Blocks::forced`), and they have every VP tag that a
/// child's VP may take (`LAST_VP_TAG`): under SVM, every child's VP takes the children's shared
/// one, which each CPU's processor maps to an ASID of its own (`Svm::OWN_VP_TAGS`).
pub(crate) fn children(children: &ChildFilter) -> Option<Children> {
    let offer = svm::shared()?;
    let forced = offer.forced;
    let child = Intercepts {
        nmi: true,
        ..forced
    }
    .for_child();
    if !offer.allows(child) {
        error!("world: children can't run: the CPUs don't allow the exits that a child needs");
        return None;
    }
    if LAST_VP_TAG > offer.max_vp_tag {
        error!("world: children can't run: the CPUs don't have the children's VP tags");
        return None;
    }
    let cpu = percpu::current();
    // SAFETY: the bootstrap processor runs this before it runs the root, so its SVM state is still
    // its own, and it holds no reference from `svm_mut`.
    let Some(state) = (unsafe { cpu.svm() }) else {
        error!("world: children can't run: the bootstrap processor has no SVM state");
        return None;
    };
    // Every CPU that runs guests has the bootstrap processor's SVM capabilities (`svm::share`
    // admits only those whose `Caps::same` holds), so its features and supported EFER bits are
    // theirs.
    let caps = state.caps().svm();
    let maps = &raw mut MAPS;
    // SAFETY: only the call that claimed the directory fills the maps, before any child exists, and
    // they never change afterwards. They're 4-KByte aligned in hv's image, at the physical address
    // that BootInfo's image location gives, as `Filter::new` requires. `children`, as every
    // `ChildFilter`, has a child's writes of the x2APIC ICR exit (hv-vp's `ChildFilter::native`),
    // so the filled MSRPM intercepts them (`Maps::fill`), as `Filter::new` requires too. Trusted
    // premise (`Filter::new`): hv labels the MSRPM's frames as frames of its guests' filters.
    let filter = unsafe {
        let efer = (*maps).fill(children);
        Filter::new(&*maps, vmx::physical(maps as u64), efer)
    };
    Some(Children {
        filter,
        exits: *children,
        forced,
        spec_ctrl_virtualized: caps.features & SPEC_CTRL_VIRT != 0,
        // Children run only on the CPUs that enumerate the bootstrap processor's controls of
        // IA32_SPEC_CTRL (`mitigation::runs_children`), so its bits are theirs.
        bits: GuestBits {
            spec_ctrl: mitigation::spec_ctrl_bits(cpu.index as usize),
            efer: caps.efer_supported & CHILD_EFER,
        },
    })
}

/// SVM's `Backend::fresh`: a new control block for a child's VP in the frame at physical address
/// `region`, from what the children's blocks share (`parts`): a VMCB with the children's filter,
/// for good a child's, whose guest may set the bits of IA32_SPEC_CTRL and IA32_EFER that
/// `children` chose. Its registers are the frame's zeros, G_PAT's among them, until CreateVp gives
/// the block the reset state (hv-vp's verified `vps::regs::reset`, with IA32_PAT's power-on value),
/// as it does VMX's.
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
pub(crate) unsafe fn fresh(parts: &Children, region: u64) -> Block {
    let vmcb = memory::virt(region).cast::<Vmcb>();
    // SAFETY: the caller took the frame from hv's pool for the block, so nothing else uses it, and
    // hv's direct map reaches it. A VMCB is integers, for which zero is a value.
    unsafe { vmcb.write_bytes(0, 1) };
    // The frame now holds zeros, the form that `Block::new` takes, and hv reaches it at its linear
    // address, through which only this block accesses it from now on. `CHILD_EFER` leaves SVME out.
    // Trusted premise (`Handle::claim`, through `Block::new`): the frame holds no frame of hv's
    // guests' tables while the claim lasts. The block ends the claim as its VP goes
    // (`Backend::retire`), before hv-vp gives the frame back to the pool.
    Block::new(
        region,
        vmcb,
        Tracked::assume_new(),
        percpu::handle(),
        &parts.filter,
        true,
        parts.spec_ctrl_virtualized,
        parts.bits,
    )
}

/// SVM's `Backend::forced`.
pub(crate) fn forced(parts: &Children) -> Intercepts {
    parts.forced
}

/// SVM's `Backend::exits`: the policy that the children's permission maps were filled from.
pub(crate) fn exits(parts: &Children) -> ChildFilter {
    parts.exits
}
