// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That no VM transition switches the soft registers, by hv-hwspec's model, and what the switch's
//! contracts build on.

use hv_hwspec::regs::Reg;
use vstd::prelude::*;

use super::spec::{Own, bit, soft, unswitched, waits};
use super::{RegFile, SoftSwitch};
use crate::vmcs::SOFT_ALL;

verus! {

/// No VM transition loads or overwrites a soft register, whatever the VMCS's controls: hv-hwspec's
/// `entry_loads` and `exit_overwrites` name none of them. So hv must switch them itself, and what
/// a guest finds in them, or leaves there, is what the processor holds around its run.
pub proof fn lemma_unswitched()
    ensures
        forall|r: Reg| #[trigger] soft(r) ==> unswitched(r),
{
}

/// The full mask holds each soft register's bit, and the empty one none.
pub proof fn lemma_masks()
    ensures
        forall|r: Reg| soft(r) ==> SOFT_ALL & #[trigger] bit(r) != 0 && 0u8 & bit(r) == 0,
{
    assert(forall|b: u8|
        b == 1 || b == 2 || b == 4 || b == 8 || b == 0x10 || b == 0x20 ==> 0x3fu8 & b != 0 && 0u8
            & b == 0) by (bit_vector);
}

/// Nothing was done: the same is still due to the guest.
pub(crate) proof fn lemma_waits<R: RegFile>(s: SoftSwitch<R>, g: Own)
    ensures
        waits(s, g, s, g),
{
    reveal(waits);
}

} // verus!
