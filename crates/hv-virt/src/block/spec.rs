// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::prim::CpuId;

verus! {

/// Where a control block stands with the CPUs.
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
}

} // verus!
