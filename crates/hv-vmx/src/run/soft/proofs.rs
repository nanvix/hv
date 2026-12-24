// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That no VM transition switches the soft registers, by hv-hwspec's model, what the switch's
//! contracts build on, and what they add up to over several entries (`lemma_own_again`).

use hv_hwspec::regs::Reg;
use vstd::prelude::*;

use super::spec::{Own, bit, ran, soft, unswitched, waits};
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

/// A guest finds in the soft registers what it left there, though another guest entered in between
/// (T6): guest `g` ran and left `h`, then guest `o` had an entry, and then the first guest ran again.
/// The four switches are the processor's, before the first entry and after each.
pub proof fn lemma_own_again<R: RegFile>(
    switches: [SoftSwitch<R>; 4],
    g: Own,
    h: Own,
    again: Own,
    o: Own,
    p: Own,
)
    requires
        g.child || o.child,
        ran(switches[0], g, switches[1], h),
        ran(switches[1], o, switches[2], p) || waits(switches[1], o, switches[2], p),
        ran(switches[2], h, switches[3], again),
    ensures
        forall|r: Reg|
            soft(r) ==> #[trigger] (switches[3].runs().last().found)(r) == (
            switches[1].runs().last().left)(r),
{
    reveal(ran);
    reveal(waits);
}

/// Nothing was done: the same is still due to the guest.
pub(crate) proof fn lemma_waits<R: RegFile>(s: SoftSwitch<R>, g: Own)
    ensures
        waits(s, g, s, g),
{
    reveal(waits);
}

} // verus!
