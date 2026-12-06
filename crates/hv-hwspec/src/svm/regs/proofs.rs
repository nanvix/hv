// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the register file across SVM's world switches: #VMEXIT overwrites only registers
//! that VMRUN loaded, and VMRUN and VMLOAD move disjoint sets of registers.

use vstd::prelude::*;

use super::*;
use crate::regs::*;

verus! {

/// #VMEXIT overwrites only registers that VMRUN loaded, and no register is both VMRUN's and
/// VMLOAD's to move, so each register that a VMCB holds is switched by one of them alone.
pub proof fn lemma_switch_groups(vintr_masking: bool, spec_ctrl: bool, r: Reg)
    ensures
        vmexit_overwrites(vintr_masking, spec_ctrl, r) ==> vmrun_loads(vintr_masking, spec_ctrl, r),
        !(vmrun_loads(vintr_masking, spec_ctrl, r) && vmload_loads(r)),
{
}

} // verus!
