// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::CpuId;

use crate::caps::Caps;

use super::ControlBlock;

verus! {

/// Where a control block stands with the CPUs, and whose VP it holds.
pub struct Placement {
    /// The physical address that names the block to the hardware.
    pub id: u64,
    /// The CPU on which the block is active (VMX: VMPTRLD loaded it there, and no VMCLEAR
    /// cleared it since; SVM: it ran there, and its clean bits weren't cleared since). A block
    /// moves to another CPU only after it's cleared (§4.4's VMCS migration).
    pub cpu: Option<CpuId>,
    /// An entry ran since the block was last cleared (VMX: its launch state is launched, so the
    /// next entry is VMRESUME).
    pub launched: bool,
    /// The block holds a child's VP, as the backend fixed when it created the block. Every entry
    /// of a child's block needs the intercepts that a child can't turn off
    /// (`Intercepts::child_safe`).
    pub child: bool,
}

/// Every CPU with `caps` accepts `b`'s controls (`Processor::lemma_controls_ok`): the root of the
/// nested tables is 4-KByte aligned and addressable, the VP's tag is one that the CPUs have, the
/// CPUs allow the intercepts, NMIs exit (which the NMI window needs, VMX: virtual NMIs), hv arms
/// the guest timer only where there is one, and the filter that `b` holds is usable
/// (`ControlBlock::filter_ok`). It reads only the view's controls and
/// the filter, so the setters of the guest's state keep it.
pub open spec fn controls_wf<B: ControlBlock>(b: &B, caps: Caps) -> bool {
    let g = b.guest();
    &&& g.nested_root % 4096 == 0 && g.nested_root >> caps.phys_width == 0
    &&& 1 <= g.vp_tag <= caps.max_vp_tag
    &&& caps.allows(g.intercepts) && g.intercepts.nmi
    &&& g.timer is Some ==> caps.time_bound is GuestTimer
    &&& b.filter_ok(caps)
}

} // verus!
