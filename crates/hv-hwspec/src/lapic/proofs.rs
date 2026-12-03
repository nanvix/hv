// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC's fixed interrupts.

use vstd::prelude::*;

use super::*;

verus! {

/// `highest_below(s, n)` is the highest vector below `n` whose flag is set, or `None` when no
/// flag below `n` is set.
pub proof fn lemma_highest_below(s: Seq<bool>, n: nat)
    requires
        n <= 256,
        n <= s.len(),
    ensures
        match highest_below(s, n) {
            Some(v) => v < n && s[v as int] && forall|w: int| v < w < n ==> !s[w],
            None => forall|w: int| 0 <= w < n ==> !s[w],
        },
    decreases n,
{
    if n > 0 && !s[n - 1] {
        lemma_highest_below(s, (n - 1) as nat);
    }
}

/// `highest(s)` is the highest vector whose flag is set, or `None` when none is.
pub proof fn lemma_highest(s: Seq<bool>)
    requires
        s.len() == 256,
    ensures
        match highest(s) {
            Some(v) => s[v as int] && forall|w: int| v < w < 256 ==> !s[w],
            None => forall|w: int| 0 <= w < 256 ==> !s[w],
        },
{
    lemma_highest_below(s, 256);
}

/// A higher vector has no lower interrupt-priority class.
pub proof fn lemma_class_monotonic(v: u8, w: u8)
    requires
        v <= w,
    ensures
        class(v) <= class(w),
{
    assert(v <= w ==> v >> 4u8 <= w >> 4u8) by (bit_vector);
}

/// The interrupt that the APIC dispatches outranks every interrupt in service, so the next EOI
/// ends it, and the ISR is as before the dispatch.
pub proof fn lemma_eoi_ends_dispatched(l: Lapic)
    requires
        lapic_wf(l),
        pending(l) is Some,
    ensures
        ({
            let v = pending(l)->0;
            let (post, broadcast) = eoi(dispatch(l, v));
            &&& post.isr == l.isr
            &&& post.irr == l.irr.update(v as int, false)
            &&& broadcast == if l.tmr[v as int] && !bit(l.svr as u64, 12) {
                Some(v)
            } else {
                None
            }
        }),
{
    let v = pending(l)->0;
    let d = dispatch(l, v);
    lemma_highest(l.isr);
    lemma_highest(l.irr);
    lemma_highest(d.isr);
    if l.isr[v as int] {
        lemma_class_monotonic(v, isrv(l));
    }
    assert(d.isr[v as int]);
    if highest(d.isr) != Some(v) {
        let h = highest(d.isr)->0;
        assert(v <= h);
        assert(l.isr[h as int]);
        assert(h <= isrv(l));
        lemma_class_monotonic(v, h);
        lemma_class_monotonic(h, isrv(l));
    }
    assert(eoi(d).0.isr =~= l.isr);
}

/// A MOV from CR8 reads back CR8 bits 3:0 of the last MOV to CR8.
pub proof fn lemma_cr8_round_trip(value: u64)
    ensures
        cr8_from_tpr(tpr_from_cr8(value)) == value & 0xf,
{
    assert(((((value & 0xf) << 4u64) as u8) >> 4u8) as u64 == value & 0xf) by (bit_vector);
}

} // verus!
