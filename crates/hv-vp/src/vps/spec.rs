// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use hv_abi_verus::register::register_name as name;
use hv_partition::ports::spec::stage_b;
use hv_spec::abi::reg_value;
use hv_spec::prim::Frame;
use hv_spec::state::{Event, FrameState};

use super::policy::spec::limits_ok;
use super::regs::spec::agrees;
use super::xsave::spec::table_ok;
use super::*;
use crate::apic::regs::spec::{reads_side, tpr_class};
use crate::apic::{activity_view, from_child, sourced, tied, view_of};
use crate::directory::count::Writer;
use crate::directory::protocol::Status;
use crate::directory::slot::MAX_CPUS;
use crate::directory::spec::key;

verus! {

/// Frame `f` is one of `frames`, by page number.
pub open spec fn has_frame(frames: [u64; 4], f: Frame) -> bool {
    f == frames[0] as nat || f == frames[1] as nat || f == frames[2] as nat || f == frames[3] as nat
}

/// The frames of `frames`, by page number.
pub open spec fn frame_set(frames: [u64; 4]) -> Set<Frame> {
    set![frames[0] as nat, frames[1] as nat, frames[2] as nat, frames[3] as nat]
}

/// The frames of a partition's metadata, `owners`, by the VP that each belongs to, that belong to the
/// VPs below index `i`.
pub open spec fn below(owners: Map<Frame, nat>, i: nat) -> Set<Frame> {
    owners.dom().filter(|f: Frame| owners[f] < i)
}

/// The frames of `f` are distinct.
pub open spec fn distinct(f: [u64; 4]) -> bool {
    &&& f[0] != f[1]
    &&& f[0] != f[2]
    &&& f[0] != f[3]
    &&& f[1] != f[2]
    &&& f[1] != f[3]
    &&& f[2] != f[3]
}

/// `m` with frames `f` in state `s`.
pub open spec fn with_frames(m: Map<Frame, FrameState>, f: [u64; 4], s: FrameState) -> Map<
    Frame,
    FrameState,
> {
    m.insert(f[0] as nat, s).insert(f[1] as nat, s).insert(f[2] as nat, s).insert(f[3] as nat, s)
}

/// The APIC side `side` that the record of a VP of partition `p`, which is in setup, holds: one
/// exactly if the VP is a stage B one (`apic`, `Record::side`), with its vLAPIC tied to its pending
/// events (`apic::tied`), which come from sources that hv-spec permits at the VP
/// (`apic::sourced`), as the lock of the VP's slot holds the side that FinalizePartition moves
/// there. It's opaque, so that the port's invariant brings no quantifier of `tied` into the proofs
/// that keep it, as long as the record keeps its side and its stage.
#[verifier::opaque]
pub open spec fn side_wf(side: Option<Local>, apic: bool, p: nat) -> bool {
    &&& (side is Some) == apic
    &&& side matches Some(l) ==> tied(l) && sourced(l.events@, p)
}

/// The seal of an APIC side (`apic::history::LocalHistory::sealed`) that an entry keeps, `seal`, is
/// there, and sealed. It's opaque, so that the port's proofs that keep an entry's seal don't
/// unfold the token's value.
#[verifier::opaque]
pub open spec fn sealed(seal: Option<LocalHistory::sealed>) -> bool {
    seal matches Some(t) && t.value()
}

/// The view of a stage B VP whose partition is in setup, with registers `regs` and activity
/// `activity`, holds the APIC side that its record holds, `side`: its registers hold the side as
/// hv-spec's model reads them (`apic::regs::spec::reads_side`), and its activity is the side's.
/// `entry_wf` ties its events to the same side separately. Keeping this predicate opaque lets
/// changes to the events preserve the register and activity view without unfolding it.
#[verifier::opaque]
pub open spec fn side_view(regs: Regs, activity: Activity, side: Option<Local>) -> bool {
    side matches Some(l) ==> {
        &&& reads_side(regs, view_of(Some(l))->Some_0)
        &&& activity == activity_view(l.activity)
    }
}

/// APIC side `l` is VP view `vp`'s: `vp`'s registers hold `l`'s as hv-spec's model reads them
/// (`apic::regs::spec::reads_side`), and `vp`'s pending events, the NMI and the latched INIT and
/// SIPI among them, and its activity are `l`'s. A stage B VP's view in setup holds its record's
/// side so (`side_view`, and `Children::entry_wf`'s events), and FinalizePartition writes the side
/// into the VP's slot so (`Vps::handed`).
pub open spec fn agrees_side(vp: Vp, l: LocalView) -> bool {
    &&& reads_side(vp.regs, l)
    &&& vp.events == l.events
    &&& vp.activity == l.activity
}

/// Whether hv keeps a partition's hypercall page and its reference TSC page, by its MSR policy
/// `msrs`, if its VMM set one.
pub open spec fn keeps_of(msrs: Option<Set<nat>>) -> (bool, bool) {
    (keeps_page_of(msrs), keeps_tsc_page_of(msrs))
}

/// `M` deems a record parked under a slot's VP tag exactly when it's parkable and carries that tag
/// (`Record::parked_under`), as `Children::new` requires. It's opaque, so that the port's
/// invariant, whose entries each name a parked record, brings `parkable`'s idle, XSAVE, and area
/// conditions only into the proofs that read or change a record's state, through
/// `proofs::lemma_parked`, and not into every query of the module (#2487).
#[verifier::opaque]
pub open spec fn parks_parkable<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>() -> bool {
    forall|k: nat, t: nat, r: Record<B>| #[trigger]
        M::parked(k, t, r) == r.parked_under::<M>(M::caps(), k, t)
}

/// Entry `o` without its claim.
pub(super) open spec fn unclaimed<B: 'static, M: Records<Record<B>> + 'static>(
    o: Option<Entry<B, M>>,
) -> Option<Entry<B, M>> {
    match o {
        Some(e) => Some(Entry { claim: None, ..e }),
        None => None,
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// VP `i` of partition `p` exists: its slot has an entry.
    pub(super) open spec fn present(&self, p: nat, i: nat) -> bool {
        &&& p < self.phases@.len()
        &&& i < MAX_VPS
        &&& self.entries@[key(p, i) as int] is Some
    }

    /// The port keeps a history entry under slot key `k` (`starts`), which is of the history whose
    /// instance is `inst`, and holds VP view `vp`'s APIC side (`agrees_side`).
    pub(super) open spec fn started(&self, k: nat, inst: InstanceId, vp: Vp) -> bool {
        &&& self.starts@.contains_key(k)
        &&& self.starts@[k].instance_id() == inst
        &&& self.starts@[k].value() matches Some(l) && agrees_side(vp, l)
    }

    /// The entry of VP `i` of partition `p`, which exists.
    pub(super) open spec fn entry(&self, p: nat, i: nat) -> Entry<B, M> {
        self.entries@[key(p, i) as int]->Some_0
    }

    /// The VPs of partition `p`, by index.
    pub(super) open spec fn vps_of(&self, p: nat) -> Map<nat, Vp> {
        if self.vps@.contains_key(p) {
            self.vps@[p]
        } else {
            Map::empty()
        }
    }

    /// The pool frames of partition `p`'s VPs' records, and the VP that each belongs to.
    pub(super) open spec fn owners_of(&self, p: nat) -> Map<Frame, nat> {
        if self.owners@.contains_key(p) {
            self.owners@[p]
        } else {
            Map::empty()
        }
    }

    /// The lock holder holds VP `i` of partition `p`.
    pub(super) open spec fn holds_vp(&self, p: nat, i: nat) -> bool {
        self.held matches Some((q, j)) && q as nat == p && j as nat == i
    }

    /// VP `i` of partition `p` is parked shut: its entry keeps the slot's token for its record.
    pub(super) open spec fn parked(&self, p: nat, i: nat) -> bool {
        self.present(p, i) && self.entry(p, i).shut
    }

    /// The port owns the record of VP `i` of partition `p`: the partition is in setup, or the
    /// lock holder holds the VP.
    pub(super) open spec fn owned(&self, p: nat, i: nat) -> bool {
        self.phases@[p as int] == directory::Phase::Setup || self.holds_vp(p, i)
    }

    /// Frame `f`, by page number, belongs to VP `i` of partition `p`.
    pub(super) open spec fn owns_frame(&self, p: nat, f: u64, i: nat) -> bool {
        self.owners_of(p).contains_key(f as nat) && self.owners_of(p)[f as nat] == i
    }

    /// The entry of VP `i` of partition `p`, which exists, agrees with its view: its slot is the
    /// VP's, its run page and frames are the view's, and it holds a claim on its record while
    /// the port owns the record, which can then be parked, agrees with the view, and has the
    /// entry's limits. A stage B VP's entry then also holds its view's IA32_TSC_DEADLINE, which
    /// its record doesn't (`regs::spec::holds`), and its view's CR8, the TPR's class
    /// (`apic::regs::spec::tpr_class`), and in setup, its record holds its APIC side
    /// (`side_wf`), whose registers and activity the view holds (`side_view`) and whose pending
    /// events are exactly the view's. The view marks a stage B VP
    /// (`ports::spec::stage_b`) exactly when the entry's stage (`apic`) says so, which is the
    /// record's while the port owns the record. While the VP is parked shut, the entry holds the
    /// slot's token for the parked record, which agrees with the view, and has the entry's stage,
    /// unless the view is stale. A VP of a child in setup isn't shut down, and a finalized child's
    /// VP that the view shows shut down, and that the lock holder doesn't hold, is parked shut by
    /// the port, so its view isn't stale. The view's pending events come from sources that hv-spec
    /// permits at a child's VP. The entry's mark is its slot's APIC side's, and while the port holds
    /// a finalized stage B VP, or parked it shut with a view that isn't stale, it holds the view's
    /// pending events: every hold of the side marks it with the events that the view takes. It
    /// holds the side's activity too, which isn't halted if the view shows the VP shut down: the
    /// hold that refreshes the view of a VP that shut down leaves its side not halted
    /// (`apic::shut::refresh`). The side's seal (`apic::history::LocalHistory::sealed`) is the
    /// setup claim's, and the entry's once the child is finalized, while the port holds the VP or
    /// parked it shut. While the port holds a finalized stage B VP, or parked it shut with a view
    /// that isn't stale, the side is sealed: the port's holds of the side seal it, and only the
    /// slot's holder unseals it, which no dispatch is then. So the port's later holds find the side
    /// clean (`apic::history::LocalHistory::sealed_clean`), keeping the mark
    /// (`apic::history::keeps`). The entry's mark of its slot's event words has a stage A VP's
    /// view's events, and the words are sealed, so they hold them, while the port owns the record,
    /// or parked the VP shut with a view that isn't stale.
    pub(super) open spec fn entry_wf(&self, p: nat, i: nat) -> bool {
        let e = self.entry(p, i);
        let vp = self.vps_of(p)[i];
        let phase = self.phases@[p as int];
        &&& e.slot.key() == key(p, i)
        &&& e.slot.cpus() == self.directory.cpus()
        &&& vp.run_page == set![e.run_page[0] as nat, e.run_page[1] as nat]
        &&& phase != directory::Phase::None
        &&& (e.claim is Some) == self.owned(p, i)
        &&& stage_b(vp) == e.apic
        &&& (e.claim matches Some(c) ==> {
            &&& e.slot.owns(c)
            &&& c.status() == if phase == directory::Phase::Setup {
                Status::Setup
            } else {
                Status::Held
            }
            &&& M::parked(e.slot.key(), e.slot.tag(), c.record())
            &&& agrees(vp, e.limits.features, c.record())
            &&& c.record().limits == e.limits
            &&& phase == directory::Phase::Setup ==> table_ok(vp.cpuid, c.record())
            &&& phase == directory::Phase::Setup ==> side_wf(c.record().side, c.record().apic, p)
            &&& phase == directory::Phase::Setup ==> side_view(
                vp.regs,
                vp.activity,
                c.record().side,
            )
            &&& phase == directory::Phase::Setup ==> (c.record().side matches Some(l) ==> vp.events
                == l.events@)
            &&& c.record().apic ==> reg_value(vp.regs, name::TSC_DEADLINE.0 as nat)
                == e.deadline as int
            &&& c.record().apic ==> tpr_class(vp.regs) == e.cr8 as int
            &&& c.record().apic == e.apic
            &&& c.words() is Some
            &&& if phase == directory::Phase::Setup {
                c.sealed() is Some
            } else {
                c.sealed() is None && e.seal@ is Some
            }
        })
        &&& limits_ok(vp.cpuid, e.limits)
        &&& distinct(e.frames)
        &&& self.owns_frame(p, e.frames[0], i)
        &&& self.owns_frame(p, e.frames[1], i)
        &&& self.owns_frame(p, e.frames[2], i)
        &&& self.owns_frame(p, e.frames[3], i)
        &&& forall|ev: Event| #[trigger] vp.events.contains(ev) ==> from_child(ev, p)
        &&& e.shut == (e.token@ is Some)
        &&& e.shut ==> phase == directory::Phase::Finalized && !self.holds_vp(p, i)
        &&& (e.token@ matches Some(t) ==> {
            &&& e.slot.redeems(t)
            &&& M::parked(e.slot.key(), e.slot.tag(), t.value().1)
            &&& !e.stale ==> agrees(vp, e.limits.features, t.value().1)
            &&& !e.stale && t.value().1.apic ==> reg_value(vp.regs, name::TSC_DEADLINE.0 as nat)
                == e.deadline as int
            &&& !e.stale && t.value().1.apic ==> tpr_class(vp.regs) == e.cr8 as int
            &&& !e.stale ==> t.value().1.apic == e.apic
        })
        &&& phase == directory::Phase::Setup ==> !(vp.activity is Shutdown)
        &&& phase == directory::Phase::Finalized && !self.holds_vp(p, i) && vp.activity is Shutdown
            ==> e.shut && !e.stale
        &&& e.mark@.instance_id() == e.slot.apic_id()
        &&& e.seal@ matches Some(t) ==> t.instance_id() == e.slot.apic_id()
        &&& e.shut ==> e.seal@ is Some
        &&& e.words@.instance_id() == e.slot.events_id()
        &&& !e.apic ==> {
            &&& e.words@.value().events == vp.events
            &&& e.claim matches Some(c) ==> c.words()->Some_0.value() is Shut
            &&& e.token@ matches Some(t) ==> e.stale || t.words().value() is Shut
        }
        &&& e.apic && phase == directory::Phase::Finalized && (e.claim is Some || (e.shut
            && !e.stale)) ==> {
            &&& e.mark@.value().events == vp.events
            &&& vp.activity is Shutdown ==> !(e.mark@.value().activity is Halted)
            &&& sealed(e.seal@)
        }
    }

    /// Frame `f` of partition `p`'s metadata is one of its VP's frames.
    pub(super) open spec fn owned_frame(&self, p: nat, f: Frame) -> bool {
        let i = self.owners_of(p)[f];
        &&& self.present(p, i)
        &&& has_frame(self.entry(p, i).frames, f)
    }

    /// Partition `p`'s view, entries, and metadata agree.
    pub(super) open spec fn part_wf(&self, p: nat) -> bool {
        &&& forall|i: nat|
            #![trigger self.vps_of(p).contains_key(i)]
            #![trigger self.present(p, i)]
            self.vps_of(p).contains_key(i) == self.present(p, i)
        &&& forall|i: nat| #[trigger] self.present(p, i) ==> self.entry_wf(p, i)
        &&& forall|f: Frame| #[trigger] self.owners_of(p).contains_key(f) ==> self.owned_frame(p, f)
    }

    /// The VP that the lock holder holds exists in a finalized partition.
    pub(super) open spec fn held_wf(&self) -> bool {
        self.held matches Some((p, i)) ==> {
            &&& self.present(p as nat, i as nat)
            &&& self.phases@[p as int] == directory::Phase::Finalized
        }
    }

    /// The high-water marks bound the VPs' slots: each VP's index is below its partition's mark,
    /// and its partition below `ptop`.
    pub(super) open spec fn bounds_wf(&self) -> bool {
        &&& self.tops@.len() == self.phases@.len()
        &&& self.ptop <= self.phases@.len()
        &&& forall|p: int| 0 <= p < self.tops@.len() ==> #[trigger] self.tops@[p] <= MAX_VPS
        &&& forall|p: nat, i: nat| #[trigger]
            self.present(p, i) ==> p < self.ptop && i < self.tops@[p as int]
    }

    /// The MSR policy that partition `p`'s VMM set, if any.
    pub(super) open spec fn policy_of(&self, p: nat) -> Option<Set<nat>> {
        if self.msrs@.contains_key(p) {
            self.msrs@[p]
        } else {
            None
        }
    }

    /// Each partition slot's flags say whether hv keeps its hypercall page and its reference TSC
    /// page, by its MSR policy.
    pub(super) open spec fn keeps_wf(&self) -> bool {
        &&& self.keeps@.len() == self.phases@.len()
        &&& forall|p: int|
            0 <= p < self.keeps@.len() ==> #[trigger] self.keeps@[p] == keeps_of(
                self.policy_of(p as nat),
            )
    }

    /// The port holds the right to write each partition slot's words in the directory, with no
    /// write open (`Directory::set_words`).
    pub(super) open spec fn writers_held(&self) -> bool {
        forall|p: nat|
            p < self.phases@.len() ==> #[trigger] self.writers@.contains_key(p)
                && self.directory.writes(p, self.writers@[p])
    }

    /// Partition slot `p`'s words, as the port keeps them: its TSC offset and its synthetic MSRs.
    pub(super) open spec fn words(&self, p: nat) -> Writer {
        Writer {
            open: false,
            tsc_offset: self.offsets@[p as int],
            guest_os_id: self.pages@[p as int].guest_os_id,
            hypercall_msr: self.pages@[p as int].hypercall,
            reference_tsc: self.pages@[p as int].reference_tsc,
        }
    }

    /// The port holds the right to write each partition slot's words in the directory, and the
    /// words there are the port's own (`Directory::set_words`): the directory's whenever the
    /// table's lock is free.
    pub(super) open spec fn writers_wf(&self) -> bool {
        &&& self.writers_held()
        &&& forall|p: nat|
            p < self.phases@.len() ==> #[trigger] self.writers@[p].value() == self.words(p)
    }

    /// The port's invariant.
    pub(super) open spec fn inv(&self) -> bool {
        &&& self.directory.wf()
        &&& self.directory.cpus() <= MAX_CPUS
        &&& self.directory.rules().star_low_reserved == abi::star_low_reserved()
        &&& self.phases@.len() <= self.directory.len()
        &&& self.phases@.len() < 0x1_0000
        &&& self.offsets@.len() == self.phases@.len()
        &&& self.pages@.len() == self.phases@.len()
        &&& self.entries@.len() == self.phases@.len() * MAX_VPS
        &&& parks_parkable::<B, M>()
        &&& forall|p: nat| #[trigger] self.part_wf(p)
        &&& self.held_wf()
        &&& self.bounds_wf()
    }
}

} // verus!
