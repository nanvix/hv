// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That no VM transition switches the registers that hv-vmx's code does, by hv-hwspec's model, what
//! the switch's contracts build on, what they add up to over several entries (`lemma_own_again`) and
//! on another processor (`lemma_own_elsewhere`), and what's due to a guest whose block hv puts back
//! (`lemma_put_back`).

use hv_hwspec::regs::{Mode, Reg};
use hv_intrinsics::msr::switched;
use hv_virt::held::software;
use vstd::prelude::*;

use super::spec::{
    Own, bit, covered, due, in_mode, one_entry, others_keep, put_back, ran, soft, unswitched, waits,
};
use super::{RegFile, SoftSwitch};
use crate::vmcs::SOFT_ALL;

verus! {

/// No VM transition loads or overwrites a register that hv-vmx's code switches, or one that hv switches
/// itself (`held::software`), whatever the VMCS's controls: hv-hwspec's `entry_loads` and
/// `exit_overwrites` name none of them. So hv must switch them itself, and what a guest finds in them,
/// or leaves there, is what the processor holds right around its run.
pub proof fn lemma_unswitched()
    ensures
        forall|r: Reg| #[trigger] covered(r) ==> unswitched(r),
        forall|r: Reg| #[trigger] software(r) ==> unswitched(r),
{
}

/// The MSRs that hv switches itself, as a token tells of them (`held::software`), are the ones that
/// verified code can't write (hv-intrinsics' `msr::switched`).
pub proof fn lemma_unwritten(msr: u32)
    ensures
        switched(msr) == software(Reg::Msr(msr)),
{
}

/// What the processor holds in soft register `r` once hv has loaded `v` into it is `v` itself, but
/// for DR6, of which the processor fixes some bits (`RegFile::dr6`).
pub proof fn lemma_loaded<R: RegFile>(s: SoftSwitch<R>, r: Reg, v: u64)
    ensures
        r != Reg::Dr(6) ==> s.loaded(r, v) == v,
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

/// What's due to guest `g` stays as it was, however many entries other guests have meanwhile:
/// guest `o[i]` had entry `i`, which left it as `p[i]`. The switches are the processor's, before the
/// first of these entries and after each.
proof fn lemma_due_stays<R: RegFile>(switches: Seq<SoftSwitch<R>>, o: Seq<Own>, p: Seq<Own>, g: Own)
    requires
        switches.len() == o.len() + 1,
        p.len() == o.len(),
        forall|i: int|
            0 <= i < o.len() ==> (g.child || (#[trigger] o[i]).child) && one_entry(
                switches[i],
                o[i],
                switches[i + 1],
                p[i],
            ),
    ensures
        forall|r: Reg|
            covered(r) ==> #[trigger] due(switches.last(), g, r) == due(switches[0], g, r),
    decreases o.len(),
{
    if o.len() > 0 {
        let n = o.len() - 1;
        lemma_due_stays(switches.drop_last(), o.drop_last(), p.drop_last(), g);
        reveal(ran);
        reveal(waits);
        reveal(put_back);
        assert(switches.drop_last().last() == switches[n]);
        assert(switches.last() == switches[n + 1]);
        assert(g.child || o[n].child);
        assert(others_keep(switches[n], o[n], switches[n + 1]));
    }
}

/// The part of a register that two modes have is the same in either order, and each mode's own is
/// whole in that mode.
proof fn lemma_in_modes(a: Mode, b: Mode, r: Reg, x: int)
    requires
        0 <= x <= u64::MAX || !(r is Gpr),
    ensures
        in_mode(a, r, in_mode(b, r, x)) == in_mode(b, r, in_mode(a, r, x)),
        in_mode(a, r, in_mode(a, r, x)) == in_mode(a, r, x),
{
    let y = x as u64;
    assert((y & 0xffff_ffff) & 0xffff_ffff == y & 0xffff_ffff) by (bit_vector);
    assert(0u64 & 0xffff_ffff == 0) by (bit_vector);
}

/// A guest finds in the registers that hv-vmx's code switches what it left there, however many
/// entries other guests had in between (T6): guest `g` ran and left `h`, then guest `o[i]` had
/// entry `i`, for each `i`, and then the first guest ran again. `switches` are the processor's,
/// after the first run and after each of these entries, `before` is the one before them, and
/// `after` the one after them. Of a general register, this speaks of the bits that the guest's mode
/// had as it exited and has as it enters again: all that it has, unless hv changed its mode in
/// between, as when it completes a MOV to CR0 that turns on IA-32e mode.
pub proof fn lemma_own_again<R: RegFile>(
    before: SoftSwitch<R>,
    switches: Seq<SoftSwitch<R>>,
    after: SoftSwitch<R>,
    g: Own,
    h: Own,
    again: Own,
    o: Seq<Own>,
    p: Seq<Own>,
)
    requires
        switches.len() == o.len() + 1,
        p.len() == o.len(),
        ran(before, g, switches[0], h),
        forall|i: int|
            0 <= i < o.len() ==> (g.child || (#[trigger] o[i]).child) && one_entry(
                switches[i],
                o[i],
                switches[i + 1],
                p[i],
            ),
        ran(switches.last(), h, after, again),
    ensures
        forall|r: Reg|
            covered(r) ==> in_mode(
                switches[0].runs().last().exited_in,
                r,
                #[trigger] (after.runs().last().found)(r),
            ) == in_mode(after.runs().last().entered_in(), r, (switches[0].runs().last().left)(r)),
{
    reveal(ran);
    lemma_due_stays(switches, o, p, h);
    let (first, second) = (switches[0].runs().last(), after.runs().last());
    assert forall|r: Reg| covered(r) implies in_mode(
        first.exited_in,
        r,
        #[trigger] (second.found)(r),
    ) == in_mode(second.entered_in(), r, (first.left)(r)) by {
        assert(due(switches.last(), h, r) == due(switches[0], h, r));
        lemma_in_modes(first.exited_in, second.entered_in(), r, due(switches[0], h, r));
    }
}

/// A child finds in the same registers what it left there, on the same bits, though it runs next on
/// another processor (T6): it ran on the processor of `here` and left `h`, and then it runs on the
/// one of `there`, whatever ran on either in between. The two processors fix the same of DR6's
/// bits.
pub proof fn lemma_own_elsewhere<R: RegFile>(
    here: [SoftSwitch<R>; 2],
    there: [SoftSwitch<R>; 2],
    g: Own,
    h: Own,
    again: Own,
)
    requires
        g.child,
        ran(here[0], g, here[1], h),
        ran(there[0], h, there[1], again),
        forall|v: u64| #[trigger] there[0].loaded(Reg::Dr(6), v) == here[1].loaded(Reg::Dr(6), v),
    ensures
        forall|r: Reg|
            covered(r) ==> in_mode(
                here[1].runs().last().exited_in,
                r,
                #[trigger] (there[1].runs().last().found)(r),
            ) == in_mode(there[1].runs().last().entered_in(), r, (here[1].runs().last().left)(r)),
{
    reveal(ran);
    let (first, second) = (here[1].runs().last(), there[1].runs().last());
    assert forall|r: Reg| covered(r) implies in_mode(
        first.exited_in,
        r,
        #[trigger] (second.found)(r),
    ) == in_mode(second.entered_in(), r, (first.left)(r)) by {
        lemma_in_modes(first.exited_in, second.entered_in(), r, due(here[1], h, r));
    }
}

/// Nothing was done: the same is still due to the guest.
pub(crate) proof fn lemma_waits<R: RegFile>(s: SoftSwitch<R>, g: Own)
    ensures
        waits(s, g, s, g),
{
    reveal(waits);
}

/// What an entry did, from switch `s` and guest `g` to switch `t` and guest `a`, as hv hands the
/// guest back (`h`) once it has put back what `g`'s shadow held of its registers: a guest that
/// didn't run still waits, and one that ran was put back.
pub(crate) proof fn lemma_put_back<R: RegFile>(
    s: SoftSwitch<R>,
    g: Own,
    t: SoftSwitch<R>,
    a: Own,
    h: Own,
)
    requires
        h == (Own { soft: g.soft, gprs: g.gprs, ..a }),
    ensures
        waits(s, g, t, a) ==> waits(s, g, t, h),
        ran(s, g, t, a) ==> put_back(s, g, t, h),
{
    reveal(waits);
    reveal(ran);
    reveal(put_back);
    lemma_masks();
    if waits(s, g, t, a) {
        assert(h == a);
    }
    if ran(s, g, t, a) && !g.child {
        let run = t.runs().last();
        assert forall|r: Reg| soft(r) implies due(t, h, r) == #[trigger] (run.left)(r) by {
            assert(due(t, a, r) == (run.left)(r));
        }
    }
}

} // verus!
