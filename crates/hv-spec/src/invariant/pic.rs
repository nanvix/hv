// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The invariant's PIC events (`inv_pic`): every step keeps each VP's at most one, with an external
//! interrupt's vector.

use vstd::prelude::*;

use super::*;

verus! {

/// Pending events `after`, whose PIC events are `before`'s or one alone (`pic_from`), hold at most
/// one if `before` does.
pub proof fn lemma_pic_from(before: Set<Event>, after: Set<Event>)
    requires
        pic_one(before),
        pic_from(before, after),
    ensures
        pic_one(after),
{
    assert forall|e: Event| #[trigger] after.contains(e) && e.source is Pic implies pic_lone(
        after,
        e,
    ) by {
        if !pic_lone(after, e) {
            assert(pic_lone(before, e));
            assert forall|f: Event| #[trigger] after.contains(f) && f.source is Pic implies f
                == e by {
                if !before.contains(f) {
                    assert(pic_lone(after, f));
                }
            }
        }
    }
}

/// A state whose VPs each keep their PIC events from `s` (`pic_from`), or, if `s` doesn't have one,
/// hold at most one, keeps the invariant's PIC events.
pub proof fn lemma_pic_kept(s: State, t: State)
    requires
        inv_pic(s),
        forall|w: VpRef|
            #![trigger t.vp(w)]
            t.has_vp(w) ==> (s.has_vp(w) && pic_from(s.vp(w).events, t.vp(w).events)) || pic_one(
                t.vp(w).events,
            ),
    ensures
        inv_pic(t),
{
    reveal(pics_alone);
    assert forall|p: PartitionId, i: VpIndex|
        #![trigger t.partitions[p].vps[i]]
        t.partitions.contains_key(p) && t.partitions[p].vps.contains_key(i) implies pic_one(
        t.partitions[p].vps[i].events,
    ) by {
        let w = VpRef { partition: p, index: i };
        assert(t.has_vp(w));
        if s.has_vp(w) && pic_from(s.vp(w).events, t.vp(w).events) {
            lemma_pic_from(s.vp(w).events, t.vp(w).events);
        }
    }
}

/// A state whose partitions are each one of `s`'s, with the same VPs, keeps the invariant's PIC
/// events.
pub proof fn lemma_pic_vps(s: State, t: State)
    requires
        inv_pic(s),
        forall|p: PartitionId|
            #![trigger t.partitions[p]]
            t.partitions.contains_key(p) ==> s.partitions.contains_key(p) && t.partitions[p].vps
                == s.partitions[p].vps,
    ensures
        inv_pic(t),
{
    reveal(pics_alone);
}

/// Each VP of a state that keeps the invariant's PIC events holds at most one.
pub proof fn lemma_pic_one(s: State, v: VpRef)
    requires
        inv_pic(s),
        s.has_vp(v),
    ensures
        pic_one(s.vp(v).events),
{
    reveal(pics_alone);
}

/// DispatchVp's input leaves a VP's PIC events as `pic_from` says (`hypercall::vp::input_events`):
/// in stage B (`apic`), the run page's injection of an external interrupt, whose vector is from 16
/// to 255, becomes its only one, and in stage A the injection pends as the VMM's.
pub proof fn lemma_input_pic(apic: bool, events: Set<Event>, event: Option<nat>)
    requires
        event matches Some(vector) ==> vector == 2 || 16 <= vector <= 255,
    ensures
        pic_from(events, crate::hypercall::vp::input_events(apic, events, event)),
{
}

/// `exit::untake`'s bound on the PIC's events leaves the step to them: once hv injects a VP's PIC
/// event (`exit::inject`), which takes the PIC events of its vector (`exit::untaken`), and so all of
/// them, as the invariant keeps one at most, an `Untake` can put it back, as hv-vp's
/// `Pic::handled` gives the run page's vector back when an exit displaces its injection.
pub proof fn lemma_untake_pic(s: State, t: State, cpu: CpuId, e: Event)
    requires
        inv(s),
        crate::exit::inject(s, t, cpu, e),
        e.source is Pic,
    ensures
        exists|post: State| crate::exit::untake(t, post, cpu, e),
{
    let v = s.running(cpu);
    crate::state::proofs::lemma_running(s, cpu);
    lemma_pic_one(s, v);
    assert(pic_lone(s.vp(v).events, e));
    assert forall|f: Event| #[trigger]
        t.vp(v).events.insert(e).contains(f) && f.source is Pic implies f == e by {
        if f != e {
            assert(s.vp(v).events.contains(f));
        }
    }
    let post = t.with_vp(
        v,
        Vp {
            regs: crate::exit::untaken_regs(t.partitions[v.partition].apic, t.vp(v), e),
            events: t.vp(v).events.insert(e),
            ..t.vp(v)
        },
    );
    assert(crate::exit::untake(t, post, cpu, e));
}

} // verus!
