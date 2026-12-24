// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That no VM transition switches the soft registers, by hv-hwspec's model.

use hv_hwspec::regs::Reg;
use vstd::prelude::*;

use super::spec::{soft, unswitched};

verus! {

/// No VM transition loads or overwrites a soft register, whatever the VMCS's controls: hv-hwspec's
/// `entry_loads` and `exit_overwrites` name none of them. So hv must switch them itself, and what
/// a guest finds in them, or leaves there, is what the processor holds around its run.
pub proof fn lemma_unswitched()
    ensures
        forall|r: Reg| #[trigger] soft(r) ==> unswitched(r),
{
}

} // verus!
