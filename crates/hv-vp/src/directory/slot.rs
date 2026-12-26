// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP slots and the claims on their records, over the run-owner protocol.
//!
//! A slot's word holds the physical address of the VP's record and the VP's status: `EMPTY`,
//! `SETUP`, `IDLE`, `SHUT`, `HELD`, or `RUNNING + c` for CPU `c`. Each change of the word is one
//! atomic compare-and-swap or store, which takes the protocol's matching step, so the word always
//! shows the slot's status in the protocol. A claim is the ownership of a record: whoever changes
//! an owned slot's word holds its claim, and the record parks in the slot while the VP is idle. A
//! VP that a triple fault shut down parks behind a token (`ShutRecord`), which only `hold_shut`
//! redeems, for the record that it parked.
//!
//! Beside its word, a slot keeps the events asserted for its VP, an NMI and external interrupts by
//! vector, which wait there until a dispatch injects them, whatever the VP's status, in event
//! words with a history in logical time (`super::events`), and the VP's run counters. It also
//! keeps, behind its lock, a stage B VP's APIC side (`crate::apic`), which every slot has room
//! for, a stage A VP's included, whose lock holds none, and, while it holds no VP, the mark of that
//! side (`crate::apic::history::LocalHistory::mark`), which CreateVp gives the VP port.

use alloc::vec::Vec;
use hv_intrinsics::cpu::pause;
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_pos_bound};
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::pervasive::unreached;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref, ptr_ref};
use vstd::rwlock::RwLock;
use vstd::tokens::InstanceId;

use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::Injection;
use hv_vlapic::vlapic::Destination;

#[cfg(verus_only)]
use super::events::proofs::{lemma_covers, lemma_events_grown, lemma_has};
use super::events::protocol::EventProtocol;
#[cfg(verus_only)]
use super::events::protocol::Seal;
#[cfg(verus_only)]
use super::events::spec::{covers, gave, has, reports, shows, standing, took, vector_of};
use super::events::{Entry, EventWords, NMI, interrupt, locate};
use super::protocol::RunProtocol;
#[cfg(verus_only)]
use super::protocol::{Status, Word};
use super::{Counter, Records};
#[cfg(verus_only)]
use super::{MAX_VPS, spec::key};
use crate::apic::history::LocalHistory;
use crate::apic::send::{self, Pend, Receipt, Sender};
use crate::apic::{Activity, LocalCell, LocalPred};
use crate::child::Events;
#[cfg(verus_only)]
use crate::tags::spec_child_vp_tag;
#[cfg(verus_only)]
use spec::{below, decode, valid};

pub mod addressed;
pub mod held;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod scan;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
pub(super) mod tests;

verus! {

/// A delivery found the VP in `activity` under its APIC lock, and on `runner`, if any, after release.
pub struct Received {
    pub activity: Activity,
    pub runner: Option<u64>,
}

impl Receipt<Received> {
    /// Whether 0303h puts this VP in the VMM's wake set. A VP waiting for a SIPI is not halted.
    pub fn wakes(&self) -> (wake: bool)
        ensures
            wake == (*self matches Receipt::Taken(d) && d.activity is Halted),
    {
        matches!(self, Receipt::Taken(d) if matches!(d.activity, Activity::Halted))
    }
}

/// A slot word's status when there's no VP, in the word's bits 11:0.
pub const EMPTY: u64 = 0;

/// The status of a VP whose partition is in setup.
pub const SETUP: u64 = 1;

/// The status of an idle VP.
pub const IDLE: u64 = 2;

/// The status of a VP that a partition call, or a dispatch that checks it, holds.
pub const HELD: u64 = 3;

/// The status of an idle VP that a triple fault shut down, which no dispatch takes.
pub const SHUT: u64 = 4;

/// `RUNNING + c` is the status of a VP that CPU `c` runs.
pub const RUNNING: u64 = 0x100;

/// The bits of a slot word that hold its status.
pub const STATUS: u64 = 0xfff;

/// The bits of a slot word that hold the physical address of the VP's record.
pub const FRAME: u64 = 0x000f_ffff_ffff_f000;

/// The bits of a slot word that are always clear.
pub const RESERVED: u64 = 0xfff0_0000_0000_0000;

/// The CPUs that a slot word can name as running a VP: those below it.
pub const MAX_CPUS: u64 = 0xf00;

/// What `Slot::hold` found instead of an idle VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observed {
    Empty,
    /// A VP whose partition is in setup.
    Setup,
    /// A VP that CPU `cpu` runs.
    Running { cpu: u64 },
    /// A VP that a triple fault shut down, which only the holder of its `ShutRecord` holds
    /// (`Slot::hold_shut`).
    Shutdown,
}

/// The token of a VP that a triple fault shut down, which `Slot::park_shut` returns: its slot's
/// key, and the frame and record that it parked. Only `Slot::hold_shut` takes the VP again, and it
/// takes the token. It carries the seal of the slot's event words, `words`, as a claim does.
pub tracked struct ShutRecord<R, M: Records<R>> {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    run: RunProtocol::shut<R, M>,
    #[allow(dead_code)]
    words: EventProtocol::seal,
}

/// A VP's run counters (hv-abi's `VpStats`). Nothing relies on their values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stats {
    /// The dispatches that ran the VP.
    pub dispatches: u64,
    /// The dispatches that ended with an exit for the VMM.
    pub vmm_exits: u64,
    /// The dispatches that hv ended on its own, with nothing for the VMM.
    pub interrupted: u64,
    /// The exits that hv handled itself during the dispatches.
    pub hv_exits: u64,
}

/// The slot word with record address `frame` and status `status`.
fn word(frame: u64, status: u64) -> (v: u64)
    requires
        frame & !FRAME == 0,
        status <= STATUS,
    ensures
        v & FRAME == frame,
        v & STATUS == status,
        v & RESERVED == 0,
        status == EMPTY ==> (v == 0 <==> frame == 0),
{
    proof {
        assert(frame & !0x000f_ffff_ffff_f000u64 == 0 && status <= 0xfff ==> (frame | status)
            & 0x000f_ffff_ffff_f000u64 == frame && (frame | status) & 0xfff == status && (frame
            | status) & 0xfff0_0000_0000_0000u64 == 0 && (status == 0 ==> ((frame | status) == 0
            <==> frame == 0))) by (bit_vector);
    }
    frame | status
}

/// A slot word's token.
type WordToken<R, M> = RunProtocol::word<R, M>;

/// What a slot word's atomic keeps beside the word: the word's token, and, while the slot holds no
/// VP, the mark of the slot's APIC side (`crate::apic::history::LocalHistory::mark`), which
/// CreateVp gives the VP port for as long as the VP exists, and DeleteVp gives back, and while no
/// claim holds the slot, the side's seal (`crate::apic::history::LocalHistory::sealed`), which a
/// claim carries otherwise, or the VP port keeps while the VP is parked shut. The mark and the seal
/// of the slot's event words (`EventProtocol::mark`, `EventProtocol::seal`), the last two, go the
/// same ways, but the token of a VP that's parked shut carries that seal.
type WordGhost<R, M> = (
    WordToken<R, M>,
    Option<LocalHistory::mark>,
    Option<LocalHistory::sealed>,
    Option<EventProtocol::mark>,
    Option<EventProtocol::seal>,
);

struct_with_invariants! {
    /// A VP slot, with the events asserted for its VP, the VP's run counters, which only its
    /// dispatches change, and the lock of a stage B VP's APIC side.
    pub struct Slot<R, M: Records<R>> {
        // The macro expands the placeholders into the invariant's predicate type.
        #[allow(clippy::type_complexity)]
        word: AtomicU64<_, WordGhost<R, M>, _>,
        /// The events asserted for the VP: word `NMI` is 1 if an NMI is, else 0, and vector `v`
        /// is bit `v % 64` of word `1 + v / 64`.
        events: EventWords,
        dispatches: Counter,
        vmm_exits: Counter,
        interrupted: Counter,
        hv_exits: Counter,
        /// A stage B VP's APIC side, or none, with its history's clock (`crate::apic`).
        local: RwLock<LocalCell, LocalPred>,
        // Only ghost code reads them, and plain builds erase ghost code.
        /// The history of the VP's APIC side (`crate::apic::history`).
        #[allow(dead_code)]
        apic: Tracked<LocalHistory::Instance>,
        /// The protocol instance of the event words.
        #[allow(dead_code)]
        words: Ghost<InstanceId>,
        #[allow(dead_code)]
        instance: Tracked<RunProtocol::Instance<R, M>>,
        #[allow(dead_code)]
        key: Ghost<nat>,
        #[allow(dead_code)]
        cpus: Ghost<nat>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        predicate {
            &&& self.cpus@ <= MAX_CPUS
            &&& self.events.instance_id() == self.words@
            &&& self.local.pred().inst == self.apic@.id()
            &&& key(self.local.pred().vp.partition, self.local.pred().vp.index) == self.key@
            &&& self.local.pred().vp.index < MAX_VPS as nat
        }

        invariant on word with (instance, key, cpus, apic, words) is (v: u64, g: WordGhost<R, M>) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.0.key() == key@
            &&& valid(v)
            &&& g.0.value() == decode(v)
            &&& below(v, cpus@)
            &&& decode(v).status is Empty ==> g.1 is Some
            &&& g.1 matches Some(m) ==> m.instance_id() == apic@.id()
            &&& decode(v).status is Empty || decode(v).status is Idle ==> g.2 is Some
            &&& g.2 matches Some(s) ==> s.instance_id() == apic@.id()
            &&& decode(v).status is Empty ==> g.3 is Some
            &&& g.3 matches Some(m) ==> m.instance_id() == words@
            &&& decode(v).status is Empty || decode(v).status is Idle ==> g.4 is Some
            &&& g.4 matches Some(s) ==> s.instance_id() == words@
        }
    }
}

/// The ownership of a VP's record: the partition calls' while they set the VP up or hold it, or a
/// dispatching CPU's. It carries the seal of the slot's APIC side
/// (`crate::apic::history::LocalHistory::sealed`), which every write of the side but a delivery
/// needs, unless the VP port took it (`take_seal`), and the seal of the slot's event words
/// (`EventProtocol::seal`), which every write of them needs but the port's assertions. A dispatch
/// takes both for its run (`Slot::take_unsealed`), and puts them back before it parks the VP.
pub struct Claim<R, M: Records<R>> {
    frame: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    holder: Tracked<RunProtocol::holder<R, M>>,
    #[allow(dead_code)]
    record: Tracked<PointsTo<R>>,
    #[allow(dead_code)]
    seal: Tracked<Option<LocalHistory::sealed>>,
    #[allow(dead_code)]
    apic: Ghost<InstanceId>,
    #[allow(dead_code)]
    words: Tracked<Option<EventProtocol::seal>>,
}

/// What `Slot::create` gives the VP port: the claim on the new VP's record, and the marks of the
/// slot's APIC side (`crate::apic::history::LocalHistory::mark`) and of its event words
/// (`EventProtocol::mark`).
pub type Created<R, M> = (Claim<R, M>, Tracked<LocalHistory::mark>, Tracked<EventProtocol::mark>);

/// The slots with keys 0 to `n - 1`, all empty, under one run-owner protocol, for VPs that run on
/// the CPUs below `cpus`, and under the VP tag that CreateVp gives each slot's VP, its own if `own`
/// (`tags::spec_child_vp_tag`).
// Only ghost code reads `own`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn slots<R, M: Records<R>>(n: u64, cpus: Ghost<nat>, own: Ghost<bool>) -> (s: Vec<Slot<R, M>>)
    requires
        cpus@ <= MAX_CPUS,
    ensures
        s.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] s[k].key() == k,
        forall|k: int| 0 <= k < n ==> #[trigger] s[k].cpus() == cpus@,
        forall|k: int|
            0 <= k < n ==> #[trigger] s[k].tag() == spec_child_vp_tag(
                own@,
                k as nat / MAX_VPS as nat,
                k as nat % MAX_VPS as nat,
            ),
{
    let ghost keys = Set::<nat>::range(0, n as nat);
    let ghost tags = Map::new(
        keys,
        |k: nat| spec_child_vp_tag(own@, k / MAX_VPS as nat, k % MAX_VPS as nat),
    );
    let tracked (Tracked(instance), Tracked(words), _, _) = RunProtocol::Instance::initialize(
        keys,
        tags,
        Map::tracked_empty(),
    );
    proof {
        broadcast use vstd::set_lib::range_set_properties;

        assert forall|j: nat| j < n implies #[trigger] tags[j] == spec_child_vp_tag(
            own@,
            j / MAX_VPS as nat,
            j % MAX_VPS as nat,
        ) by {
            assert(keys.contains(j));
        }
    }
    let tracked mut words = words;
    // hv's allocator never frees, so the vector takes its final size at once rather than grow.
    let mut s: Vec<Slot<R, M>> = Vec::with_capacity(n as usize);
    let mut k: u64 = 0;
    while k < n
        invariant
            k <= n,
            s.len() == k,
            cpus@ <= MAX_CPUS,
            words.instance_id() == instance.id(),
            instance.tags() == tags,
            forall|j: nat|
                j < n ==> #[trigger] tags[j] == spec_child_vp_tag(
                    own@,
                    j / MAX_VPS as nat,
                    j % MAX_VPS as nat,
                ),
            forall|j: nat|
                k <= j < n ==> #[trigger] words.dom().contains(j) && words[j] == (Word {
                    frame: 0,
                    status: Status::Empty,
                }),
            forall|j: int| 0 <= j < k ==> #[trigger] s[j].key() == j,
            forall|j: int| 0 <= j < k ==> #[trigger] s[j].cpus() == cpus@,
            forall|j: int|
                0 <= j < k ==> #[trigger] s[j].tag() == spec_child_vp_tag(
                    own@,
                    j as nat / MAX_VPS as nat,
                    j as nat % MAX_VPS as nat,
                ),
        decreases n - k,
    {
        proof {
            assert(words.dom().contains(k as nat));
            assert(tags[k as nat] == spec_child_vp_tag(
                own@,
                k as nat / MAX_VPS as nat,
                k as nat % MAX_VPS as nat,
            ));
            assert(0u64 & 0xfff == 0 && 0u64 & 0x000f_ffff_ffff_f000u64 == 0 && 0u64
                & 0xfff0_0000_0000_0000u64 == 0) by (bit_vector);
        }
        let tracked token = words.remove(k as nat);
        let key = Ghost(k as nat);
        let instance = Tracked(instance.clone());
        let tracked (Tracked(history), Tracked(clock), _, Tracked(mark), Tracked(sealed)) =
            LocalHistory::Instance::initialize();
        let apic = Tracked(history);
        let (events, Tracked(words_mark), Tracked(words_seal)) = EventWords::new();
        let words = Ghost(events.instance_id());
        let word = AtomicU64::new(
            Ghost((instance, key, cpus, apic, words)),
            EMPTY,
            Tracked((token, Some(mark), Some(sealed), Some(words_mark), Some(words_seal))),
        );
        // The slot's VP, the one whose key the slot has.
        let ghost vp = VpRef {
            partition: k as nat / MAX_VPS as nat,
            index: k as nat % MAX_VPS as nat,
        };
        proof {
            lemma_fundamental_div_mod(k as int, MAX_VPS as int);
            lemma_mod_pos_bound(k as int, MAX_VPS as int);
        }
        let local = RwLock::new(
            LocalCell { local: None, clock: Tracked(clock) },
            Ghost(LocalPred { inst: apic@.id(), vp }),
        );
        s.push(
            Slot {
                word,
                events,
                dispatches: Counter::new(),
                vmm_exits: Counter::new(),
                interrupted: Counter::new(),
                hv_exits: Counter::new(),
                local,
                apic,
                words,
                instance,
                key,
                cpus,
            },
        );
        k += 1;
    }
    s
}

impl<R, M: Records<R>> ShutRecord<R, M> {
    pub closed spec fn instance_id(&self) -> InstanceId {
        self.run.instance_id()
    }

    /// The key of the VP's slot.
    pub closed spec fn key(&self) -> nat {
        self.run.key()
    }

    /// The frame and the record that the VP parked.
    pub closed spec fn value(&self) -> (nat, R) {
        self.run.value()
    }

    /// The seal of the slot's event words, which the token carries.
    pub closed spec fn words(&self) -> EventProtocol::seal {
        self.words
    }
}

impl<R, M: Records<R>> Claim<R, M> {
    /// The claim owns the record at the address that its slot's word names.
    pub closed spec fn wf(&self) -> bool {
        &&& self.holder@.value().frame == self.frame as nat
        &&& self.frame & !FRAME == 0
        &&& self.record@.ptr() == M::page::<R>(self.frame as nat)
        &&& self.record@.is_init()
        &&& self.seal@ matches Some(s) ==> s.instance_id() == self.apic@
    }

    /// The instance of the history of the slot's APIC side.
    pub closed spec fn apic_id(&self) -> InstanceId {
        self.apic@
    }

    /// Whether the claim carries the seal of the slot's APIC side, and if so, whether it's sealed.
    pub closed spec fn sealed(&self) -> Option<bool> {
        match self.seal@ {
            Some(s) => Some(s.value()),
            None => None,
        }
    }

    /// The seal of the slot's event words, if the claim carries it.
    pub closed spec fn words(&self) -> Option<EventProtocol::seal> {
        self.words@
    }

    /// Takes the seal of the slot's APIC side from the claim.
    pub fn take_seal(&mut self) -> (s: Tracked<LocalHistory::sealed>)
        requires
            old(self).wf(),
            old(self).sealed() is Some,
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).key() == old(self).key(),
            final(self).frame() == old(self).frame(),
            final(self).status() == old(self).status(),
            final(self).record() == old(self).record(),
            final(self).apic_id() == old(self).apic_id(),
            final(self).words() == old(self).words(),
            final(self).sealed() is None,
            s@.instance_id() == old(self).apic_id(),
            old(self).sealed() == Some(s@.value()),
    {
        let tracked s = self.seal.borrow_mut().tracked_take();
        Tracked(s)
    }

    /// Puts seal `s` of the slot's APIC side in the claim.
    // Only ghost code reads `s`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn put_seal(&mut self, s: Tracked<LocalHistory::sealed>)
        requires
            old(self).wf(),
            s@.instance_id() == old(self).apic_id(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).key() == old(self).key(),
            final(self).frame() == old(self).frame(),
            final(self).status() == old(self).status(),
            final(self).record() == old(self).record(),
            final(self).apic_id() == old(self).apic_id(),
            final(self).words() == old(self).words(),
            final(self).sealed() == Some(s@.value()),
    {
        self.seal = Tracked(Some(s.get()));
    }

    /// Puts seal `w` of the slot's event words in the claim.
    // Only ghost code reads `w`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn put_words(&mut self, w: Tracked<EventProtocol::seal>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).key() == old(self).key(),
            final(self).frame() == old(self).frame(),
            final(self).status() == old(self).status(),
            final(self).record() == old(self).record(),
            final(self).apic_id() == old(self).apic_id(),
            final(self).sealed() == old(self).sealed(),
            final(self).words() == Some(w@),
    {
        self.words = Tracked(Some(w.get()));
    }

    /// Puts seal `s` of the slot's APIC side in the claim, unless the claim has a seal.
    // Only ghost code reads `s`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn fill_seal(&mut self, s: Tracked<Option<LocalHistory::sealed>>)
        requires
            old(self).wf(),
            old(self).sealed() is None ==> s@ is Some,
            s@ matches Some(t) ==> t.instance_id() == old(self).apic_id(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).key() == old(self).key(),
            final(self).frame() == old(self).frame(),
            final(self).status() == old(self).status(),
            final(self).record() == old(self).record(),
            final(self).apic_id() == old(self).apic_id(),
            final(self).words() == old(self).words(),
            final(self).sealed() is Some,
    {
        let tracked mut s = s.get();
        proof {
            if self.seal@ is None {
                vstd::modes::tracked_swap(self.seal.borrow_mut(), &mut s);
            }
        }
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.holder@.instance_id()
    }

    /// The key of the VP's slot.
    pub closed spec fn key(&self) -> nat {
        self.holder@.key()
    }

    /// The physical address of the VP's record.
    pub closed spec fn frame(&self) -> u64 {
        self.frame
    }

    /// What the slot's word says, which only the claim's owner changes.
    pub closed spec fn status(&self) -> Status {
        self.holder@.value().status
    }

    /// The VP's record.
    pub closed spec fn record(&self) -> R {
        self.record@.value()
    }

    /// The VP's record.
    pub fn get(&self) -> (r: &R)
        requires
            self.wf(),
        ensures
            *r == self.record(),
    {
        let ptr = M::exec_page::<R>(self.frame);
        ptr_ref(ptr, Tracked(self.record.borrow()))
    }

    /// The VP's record, for changing it.
    pub fn get_mut(&mut self) -> (r: &mut R)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).key() == old(self).key(),
            final(self).frame() == old(self).frame(),
            final(self).status() == old(self).status(),
            final(self).apic_id() == old(self).apic_id(),
            final(self).words() == old(self).words(),
            final(self).sealed() == old(self).sealed(),
            *r == old(self).record(),
            *final(r) == final(self).record(),
    {
        let ptr = M::exec_page::<R>(self.frame);
        ptr_mut_ref(ptr, Tracked(self.record.borrow_mut()))
    }
}

/// The vector of `e`, as hv-spec numbers events: 2 for the NMI.
fn vector(e: Injection) -> (v: u8)
    requires
        e is Nmi || e is Interrupt,
    ensures
        v as nat == vector_of(e),
{
    match e {
        Injection::Nmi => 2,
        Injection::Interrupt { vector } => vector,
        _ => unreached(),
    }
}

impl<R, M: Records<R>> Slot<R, M> {
    pub closed spec fn key(&self) -> nat {
        self.key@
    }

    /// The VP tag under which the slot's VPs run, for good: the protocol parks and hands out the
    /// slot's records only under it (`Records::parked`).
    pub closed spec fn tag(&self) -> nat {
        self.instance@.tags()[self.key@]
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The CPUs that may run the slot's VP: those below it.
    pub closed spec fn cpus(&self) -> nat {
        self.cpus@
    }

    /// The protocol instance of the slot's event words.
    pub closed spec fn events_id(&self) -> InstanceId {
        self.events.instance_id()
    }

    /// The instance of the history of the slot's APIC side (`crate::apic::history`).
    pub closed spec fn apic_id(&self) -> InstanceId {
        self.apic@.id()
    }

    /// `claim` is this slot's.
    pub open spec fn owns(&self, claim: Claim<R, M>) -> bool {
        &&& claim.wf()
        &&& claim.instance_id() == self.instance_id()
        &&& claim.key() == self.key()
        &&& claim.apic_id() == self.apic_id()
        &&& claim.words() matches Some(w) ==> w.instance_id() == self.events_id()
    }

    /// `t` is the token of this slot's shut-down VP (`park_shut`).
    pub open spec fn redeems(&self, t: ShutRecord<R, M>) -> bool {
        &&& t.instance_id() == self.instance_id()
        &&& t.key() == self.key()
        &&& t.words().instance_id() == self.events_id()
    }

    /// Creates a VP in this slot, for a partition in setup, with its record at physical address
    /// `frame`, which `record` owns, and with no events asserted and no runs counted. The slot
    /// must be empty, or `record` comes back. The caller owns the new VP's record until it parks
    /// it, as finalizing the partition does, and keeps the marks of the slot's APIC side
    /// (`crate::apic::history::LocalHistory::mark`) and of its event words (`EventProtocol::mark`),
    /// which are sealed, until it deletes the VP (`discard`).
    pub fn create(&self, frame: u64, record: Tracked<PointsTo<R>>) -> (r: Result<
        Created<R, M>,
        Tracked<PointsTo<R>>,
    >)
        requires
            frame != 0,
            frame & !FRAME == 0,
            record@.ptr() == M::page::<R>(frame as nat),
            record@.is_init(),
        ensures
            match r {
                Ok((c, m, w)) => {
                    &&& self.owns(c)
                    &&& c.frame() == frame
                    &&& c.status() is Setup
                    &&& c.record() == record@.value()
                    &&& c.sealed() is Some
                    &&& c.words() matches Some(s) && s.value() is Shut
                    &&& m@.instance_id() == self.apic_id()
                    &&& w@.instance_id() == self.events_id()
                    &&& w@.value().events == Set::<Event>::empty()
                },
                Err(back) => back == record,
            },
    {
        proof {
            use_type_invariant(self);
            assert(0u64 & 0xfff == 0 && 0u64 & 0x000f_ffff_ffff_f000u64 == 0) by (bit_vector);
        }
        let new = word(frame, SETUP);
        let tracked mut holder: Option<RunProtocol::holder<R, M>> = None;
        let tracked mut mark: Option<LocalHistory::mark> = None;
        let tracked mut seal: Option<LocalHistory::sealed> = None;
        let tracked mut words_mark: Option<EventProtocol::mark> = None;
        let tracked mut words_seal: Option<EventProtocol::seal> = None;
        let result =
            atomic_with_ghost!(
            &self.word => compare_exchange(EMPTY, new);
            returning result;
            ghost g => {
                if result is Ok {
                    let tracked (w0, m0, s0, wm0, ws0) = g;
                    let tracked (Tracked(w), Tracked(h)) = self.instance.borrow().create(
                        self.key@,
                        frame as nat,
                        w0,
                    );
                    g = (w, None, None, None, None);
                    holder = Some(h);
                    mark = m0;
                    seal = s0;
                    words_mark = wm0;
                    words_seal = ws0;
                }
            }
        );
        match result {
            Ok(_) => {
                let tracked mut words_mark = words_mark.tracked_unwrap();
                let tracked mut words_seal = words_seal.tracked_unwrap();
                self.events.look(Tracked(&mut words_mark), Tracked(&mut words_seal));
                self.events.clear(Tracked(&mut words_mark), Tracked(&words_seal));
                self.dispatches.clear();
                self.vmm_exits.clear();
                self.interrupted.clear();
                self.hv_exits.clear();
                Ok(
                    (
                        Claim {
                            frame,
                            holder: Tracked(holder.tracked_unwrap()),
                            record,
                            seal: Tracked(seal),
                            apic: Ghost(self.apic@.id()),
                            words: Tracked(Some(words_seal)),
                        },
                        Tracked(mark.tracked_unwrap()),
                        Tracked(words_mark),
                    ),
                )
            },
            Err(_) => Err(record),
        }
    }

    /// Holds the slot's VP once it's idle, and takes its record, waiting while another caller
    /// holds it. If the slot has no idle VP, it says what it has instead. The caller runs on CPU
    /// `me`, where the VP doesn't run: a CPU that runs a VP makes no call until it parks the VP
    /// again. The proofs don't see that, so `hold` waits, rather than report `me`, if the word
    /// names it.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn hold(&self, me: u64) -> (r: Result<Claim<R, M>, Observed>)
        ensures
            r matches Ok(c) ==> self.owns(c) && c.status() is Held && M::parked(
                self.key(),
                self.tag(),
                c.record(),
            ) && c.sealed() is Some && c.words() is Some,
            r matches Err(Observed::Running { cpu }) ==> cpu < self.cpus() && cpu != me,
    {
        proof {
            use_type_invariant(self);
        }
        loop
            invariant
                self.wf(),
        {
            let v = atomic_with_ghost!(&self.word => load(); ghost g => {});
            let status = v & STATUS;
            if status == IDLE {
                let frame = v & FRAME;
                proof {
                    assert(v & 0x000f_ffff_ffff_f000u64 & !0x000f_ffff_ffff_f000u64 == 0)
                        by (bit_vector);
                }
                let held = word(frame, HELD);
                let tracked mut taken: Option<
                    (
                        RunProtocol::holder<R, M>,
                        PointsTo<R>,
                        Option<LocalHistory::sealed>,
                        Option<EventProtocol::seal>,
                    ),
                > = None;
                let result =
                    atomic_with_ghost!(
                    &self.word => compare_exchange(v, held);
                    returning result;
                    ghost g => {
                        if result is Ok {
                            let tracked (w0, m0, s0, wm0, ws0) = g;
                            let tracked (Tracked(w), Tracked(h), _, Tracked(perm)) =
                                self.instance.borrow().hold(self.key@, w0);
                            g = (w, m0, None, wm0, None);
                            taken = Some((h, perm, s0, ws0));
                        }
                    }
                );
                if result.is_ok() {
                    let tracked (h, perm, seal, words) = taken.tracked_unwrap();
                    return Ok(
                        Claim {
                            frame,
                            holder: Tracked(h),
                            record: Tracked(perm),
                            seal: Tracked(seal),
                            apic: Ghost(self.apic@.id()),
                            words: Tracked(words),
                        },
                    );
                }
            } else if status == EMPTY {
                return Err(Observed::Empty);
            } else if status == SETUP {
                return Err(Observed::Setup);
            } else if status == SHUT {
                return Err(Observed::Shutdown);
            } else if status != HELD && status - RUNNING != me {
                return Err(Observed::Running { cpu: status - RUNNING });
            }
            // A spin-wait loop, while another CPU holds the slot or took it first: `pause` saves
            // power and lets a sibling hardware thread, or a hypervisor below hv, see the spin
            // (SDM Vol. 2B, PAUSE).

            pause();
        }
    }

    /// Runs the VP that `claim` holds on CPU `cpu`, which dispatches it.
    pub fn run(&self, claim: Claim<R, M>, cpu: u64) -> (c: Claim<R, M>)
        requires
            self.owns(claim),
            claim.status() is Held,
            cpu < self.cpus(),
        ensures
            self.owns(c),
            c.frame() == claim.frame(),
            c.status() == (Status::Running { cpu: cpu as nat }),
            c.record() == claim.record(),
            c.sealed() == claim.sealed(),
            c.words() == claim.words(),
    {
        proof {
            use_type_invariant(self);
        }
        let new = word(claim.frame, RUNNING + cpu);
        let tracked holder = claim.holder.get();
        let tracked mut next: Option<RunProtocol::holder<R, M>> = None;
        atomic_with_ghost!(
            &self.word => store(new);
            ghost g => {
                let tracked (w0, m0, s0, wm0, ws0) = g;
                let tracked (Tracked(w), Tracked(h)) = self.instance.borrow().run(
                    self.key@,
                    cpu as nat,
                    w0,
                    holder,
                );
                g = (w, m0, s0, wm0, ws0);
                next = Some(h);
            }
        );
        Claim {
            frame: claim.frame,
            holder: Tracked(next.tracked_unwrap()),
            record: claim.record,
            seal: claim.seal,
            apic: claim.apic,
            words: claim.words,
        }
    }

    /// Parks the record of the VP that `claim` owns: the VP is idle in a finalized partition, under
    /// the slot's VP tag. The slot keeps the claim's seals of its APIC side and of its event words
    /// until it's held again.
    pub fn park(&self, claim: Claim<R, M>)
        requires
            self.owns(claim),
            M::parked(self.key(), self.tag(), claim.record()),
            claim.sealed() is Some,
            claim.words() is Some,
    {
        proof {
            use_type_invariant(self);
        }
        let new = word(claim.frame, IDLE);
        let tracked holder = claim.holder.get();
        let tracked record = claim.record.get();
        let tracked seal = claim.seal.get();
        let tracked words = claim.words.get();
        atomic_with_ghost!(
            &self.word => store(new);
            ghost g => {
                let tracked (w0, m0, _, wm0, _) = g;
                let tracked w = self.instance.borrow().park(self.key@, record, w0, holder, record);
                g = (w, m0, seal, wm0, words);
            }
        );
    }

    /// Parks the record of the VP that `claim` owns, which a triple fault shut down, and returns
    /// the VP's token: no dispatch takes the VP (`hold` reports `Observed::Shutdown`), and only
    /// the token's holder holds it again (`hold_shut`), for the record parked here. The VP port
    /// keeps the seal of the slot's APIC side meanwhile, so the claim carries none, and the token
    /// carries the seal of the slot's event words. The caller shows the side's mark (`mark`), which
    /// `create` gives its own caller, and `create`'s only production caller is the VP port's
    /// CreateVp, which keeps it while the VP exists. A dispatch gets no mark, so it parks its VP
    /// only with the seal back in its claim (`park`), or hands the claim back, and the
    /// `crate::child::HeldBus` that borrows the seal doesn't outlive its claim.
    // Only the precondition reads `mark`, and plain builds erase it.
    #[allow(unused_variables)]
    pub fn park_shut(&self, claim: Claim<R, M>, mark: Tracked<&LocalHistory::mark>) -> (t: Tracked<
        ShutRecord<R, M>,
    >)
        requires
            self.owns(claim),
            M::parked(self.key(), self.tag(), claim.record()),
            claim.sealed() is None,
            claim.words() is Some,
            mark@.instance_id() == self.apic_id(),
        ensures
            self.redeems(t@),
            t@.value() == (claim.frame() as nat, claim.record()),
            Some(t@.words()) == claim.words(),
    {
        proof {
            use_type_invariant(self);
        }
        let new = word(claim.frame, SHUT);
        let tracked holder = claim.holder.get();
        let tracked record = claim.record.get();
        let tracked words = claim.words.get();
        let tracked mut token: Option<RunProtocol::shut<R, M>> = None;
        atomic_with_ghost!(
            &self.word => store(new);
            ghost g => {
                let tracked (w0, m0, s0, wm0, ws0) = g;
                let tracked (Tracked(w), Tracked(s)) = self.instance.borrow().park_shut(
                    self.key@,
                    record,
                    w0,
                    holder,
                    record,
                );
                g = (w, m0, s0, wm0, ws0);
                token = Some(s);
            }
        );
        Tracked(ShutRecord { run: token.tracked_unwrap(), words: words.tracked_unwrap() })
    }

    /// Holds the slot's VP, which a triple fault shut down and `park_shut` parked with token `t`,
    /// and takes the record that it parked. Only the token's holder holds a shut-down VP, so
    /// nothing else changes the slot's word, and the hold doesn't wait. The claim carries no seal
    /// of the slot's APIC side, which the VP port kept (`park_shut`).
    #[verifier::exec_allows_no_decreases_clause]
    // Only ghost code reads `t`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn hold_shut(&self, t: Tracked<ShutRecord<R, M>>) -> (c: Claim<R, M>)
        requires
            self.redeems(t@),
        ensures
            self.owns(c),
            c.status() is Held,
            c.frame() as nat == t@.value().0,
            c.record() == t@.value().1,
            c.words() == Some(t@.words()),
            M::parked(self.key(), self.tag(), c.record()),
            c.sealed() is None,
    {
        proof {
            use_type_invariant(self);
        }
        let ghost token = t@;
        let tracked ShutRecord { run, words } = t.get();
        let tracked mut kept = Some(run);
        loop
            invariant
                self.wf(),
                self.redeems(token),
                token == t@,
                token == (ShutRecord { run, words }),
                kept == Some(run),
        {
            let v = atomic_with_ghost!(&self.word => load(); ghost g => {});
            let frame = v & FRAME;
            proof {
                assert(v & 0x000f_ffff_ffff_f000u64 & !0x000f_ffff_ffff_f000u64 == 0)
                    by (bit_vector);
            }
            let held = word(frame, HELD);
            let tracked mut taken: Option<(RunProtocol::holder<R, M>, PointsTo<R>)> = None;
            let result =
                atomic_with_ghost!(
                &self.word => compare_exchange(v, held);
                returning result;
                ghost g => {
                    if result is Ok {
                        let tracked s = kept.tracked_take();
                        let tracked (w0, m0, s0, wm0, ws0) = g;
                        let tracked (Tracked(w), Tracked(h), _, Tracked(perm)) =
                            self.instance.borrow().hold_shut(self.key@, w0, s);
                        g = (w, m0, s0, wm0, ws0);
                        taken = Some((h, perm));
                    }
                }
            );
            if result.is_ok() {
                let tracked (h, perm) = taken.tracked_unwrap();
                return Claim {
                    frame,
                    holder: Tracked(h),
                    record: Tracked(perm),
                    seal: Tracked(None),
                    apic: Ghost(self.apic@.id()),
                    words: Tracked(Some(words)),
                };
            }
            pause();
        }
    }

    /// Deletes the VP that `claim` set up or holds, and returns its record's address and the
    /// record, whose frames the caller releases. The slot keeps the marks of its APIC side, `mark`,
    /// and of its event words, `words`, which `create` gave the VP port, and the claim's seals of
    /// both, until it creates a VP again.
    // Only ghost code reads the marks, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn discard(
        &self,
        claim: Claim<R, M>,
        mark: Tracked<LocalHistory::mark>,
        words: Tracked<EventProtocol::mark>,
    ) -> (r: (u64, Tracked<PointsTo<R>>))
        requires
            self.owns(claim),
            claim.status() is Setup || claim.status() is Held,
            claim.sealed() is Some,
            claim.words() is Some,
            mark@.instance_id() == self.apic_id(),
            words@.instance_id() == self.events_id(),
        ensures
            r.0 == claim.frame(),
            r.1@.ptr() == M::page::<R>(claim.frame() as nat),
            r.1@.is_init(),
            r.1@.value() == claim.record(),
    {
        proof {
            use_type_invariant(self);
            assert(0u64 & 0xfff == 0 && 0u64 & 0x000f_ffff_ffff_f000u64 == 0 && 0u64
                & 0xfff0_0000_0000_0000u64 == 0) by (bit_vector);
        }
        let tracked holder = claim.holder.get();
        let tracked m = mark.get();
        let tracked seal = claim.seal.get();
        let tracked wm = words.get();
        let tracked ws = claim.words.get();
        atomic_with_ghost!(
            &self.word => store(EMPTY);
            ghost g => {
                let tracked (w0, _m0, _s0, _wm0, _ws0) = g;
                let tracked w = self.instance.borrow().discard(self.key@, w0, holder);
                g = (w, Some(m), seal, Some(wm), ws);
            }
        );
        (claim.frame, claim.record)
    }

    /// The VP's run counters, which any caller may read, even while the VP runs.
    pub fn stats(&self) -> Stats {
        Stats {
            dispatches: self.dispatches.get(),
            vmm_exits: self.vmm_exits.get(),
            interrupted: self.interrupted.get(),
            hv_exits: self.hv_exits.get(),
        }
    }

    /// The lock of the VP's APIC side, which holds a stage B VP's and none otherwise, with the
    /// history whose clock it holds (`crate::apic`, whose rules its holders keep), and whose
    /// predicate names the slot's VP (`LocalPred::vp`). Any CPU may take it, whatever the VP's
    /// status.
    pub fn local(&self) -> (r: (&RwLock<LocalCell, LocalPred>, Tracked<&LocalHistory::Instance>))
        ensures
            r.0.pred().inst == r.1@.id(),
            r.1@.id() == self.apic_id(),
            key(r.0.pred().vp.partition, r.0.pred().vp.index) == self.key(),
            r.0.pred().vp.index < MAX_VPS as nat,
    {
        proof {
            use_type_invariant(self);
        }
        (&self.local, Tracked(self.apic.borrow()))
    }

    /// Takes the seals of the slot's APIC side and of its event words from `claim`, which the slot
    /// owns, and unseals both, for a dispatch's writes of the side and of the words (`give`, `take`).
    /// The dispatch puts them back before it parks the VP (`Claim::put_seal`, `Claim::put_words`).
    pub fn take_unsealed(&self, claim: &mut Claim<R, M>) -> (r: (
        Tracked<LocalHistory::sealed>,
        Tracked<EventProtocol::seal>,
    ))
        requires
            self.owns(*old(claim)),
            old(claim).sealed() is Some,
            old(claim).words() is Some,
        ensures
            self.owns(*final(claim)),
            final(claim).frame() == old(claim).frame(),
            final(claim).status() == old(claim).status(),
            final(claim).record() == old(claim).record(),
            final(claim).sealed() is None,
            final(claim).words() is None,
            r.0@.instance_id() == self.apic_id(),
            !r.0@.value(),
            r.1@.instance_id() == self.events_id(),
            r.1@.value() is Open,
    {
        proof {
            use_type_invariant(self);
        }
        let Tracked(mut s) = claim.take_seal();
        let tracked mut w = claim.words.borrow_mut().tracked_take();
        proof {
            self.apic.borrow().unseal(&mut s);
        }
        self.events.unseal(Tracked(&mut w));
        (Tracked(s), Tracked(w))
    }

    /// Seals the slot's event words with the seal that `claim` carries, and marks them with the VP
    /// port's `mark` as they are now (`EventWords::look`): the port then knows the events that they
    /// hold, until a dispatch unseals them.
    // Only ghost code reads `claim`, and plain builds erase ghost code.
    #[allow(unused_variables)]
    pub fn look(&self, claim: &mut Claim<R, M>, Tracked(mark): Tracked<&mut EventProtocol::mark>)
        requires
            self.owns(*old(claim)),
            old(claim).words() is Some,
            old(mark).instance_id() == self.events_id(),
        ensures
            self.owns(*final(claim)),
            final(claim).frame() == old(claim).frame(),
            final(claim).status() == old(claim).status(),
            final(claim).record() == old(claim).record(),
            final(claim).sealed() == old(claim).sealed(),
            final(claim).words() matches Some(w) && w.value() is Shut,
            final(mark).instance_id() == self.events_id(),
            standing(final(mark).value()),
    {
        let tracked mut w = claim.words.borrow_mut().tracked_take();
        self.events.look(Tracked(mark), Tracked(&mut w));
        claim.words = Tracked(Some(w));
    }

    /// The CPU that runs the slot's VP, if the slot's word names one when the call reads it.
    pub fn runner(&self) -> (r: Option<u64>)
        ensures
            r matches Some(cpu) ==> cpu < self.cpus(),
    {
        self.observe_runner().0
    }

    /// Keep a ghost snapshot of the run-owner token at the atomic load, not a claim on the VP.
    pub(super) fn observe_runner(&self) -> (r: (Option<u64>, Ghost<WordToken<R, M>>))
        ensures
            r.1@.instance_id() == self.instance_id(),
            r.1@.key() == self.key(),
            match r.0 {
                Some(c) => c < self.cpus() && r.1@.value().status == (Status::Running {
                    cpu: c as nat,
                }),
                None => !(r.1@.value().status is Running),
            },
    {
        proof {
            use_type_invariant(self);
        }
        let ghost mut seen = None;
        let v = atomic_with_ghost!(&self.word => load(); ghost g => { seen = Some(g.0); });
        let status = v & STATUS;
        let cpu = if status >= RUNNING {
            Some(status - RUNNING)
        } else {
            None
        };
        (cpu, Ghost(seen.unwrap()))
    }

    /// Delivers `p` under this VP's lock. Only after a receipt and its hold's release, reads the
    /// runner to kick (`crate::apic`'s rule 2). No receipt means no wake and no kick.
    pub fn deliver(&self, vp: Ghost<VpRef>, sender: Sender, p: Pend) -> (r: (
        Option<Received>,
        Tracked<send::Entries>,
    ))
        requires
            key(vp@.partition, vp@.index) == self.key(),
            vp@.index < MAX_VPS as nat,
            sender.valid(vp@, p),
        ensures
            r.0 matches Some(d) ==> d.runner matches Some(cpu) ==> cpu < self.cpus(),
            send::spec::receipt(
                r.1@,
                self.apic_id(),
                vp@,
                sender,
                p,
                None,
                spec::vp_receipt(r.1@, r.0),
            ),
            send::spec::found_wf(r.1@),
    {
        let (lock, instance) = self.local();
        proof {
            // The lock names the VP whose key the slot has, `vp`: a key names one VP.
            assert(vp@ == lock.pred().vp);
        }
        let (activity, entries) = send::pend(lock, instance, vp, sender, p);
        match activity {
            Some(activity) => (Some(Received { activity, runner: self.runner() }), entries),
            None => (None, entries),
        }
    }

    /// One finalized VP's fixed (including lowest priority) or NMI bus delivery for 0303h.
    /// A miss or named drop neither wakes a VP nor reads a runner to kick.
    pub fn deliver_to(&self, vp: Ghost<VpRef>, dest: u64, logical: bool, p: Pend) -> (r: (
        Receipt<Received>,
        Tracked<send::Entries>,
    ))
        requires
            key(vp@.partition, vp@.index) == self.key(),
            vp@.index < MAX_VPS as nat,
            p matches Pend::Fixed { vector, .. } ==> vector >= 16,
        ensures
            r.0 matches Receipt::Taken(d) ==> d.runner matches Some(cpu) ==> cpu < self.cpus(),
            send::spec::receipt(
                r.1@,
                self.apic_id(),
                vp@,
                Sender::Vmm,
                p,
                Some(
                    if logical {
                        Destination::Logical(dest)
                    } else {
                        Destination::Physical(dest)
                    },
                ),
                spec::at_receiver(r.0),
            ),
    {
        let (lock, instance) = self.local();
        proof {
            assert(vp@ == lock.pred().vp);
        }
        let d = if logical {
            Destination::Logical(dest)
        } else {
            Destination::Physical(dest)
        };
        let (receipt, entries) = send::pend_at(lock, instance, vp, Sender::Vmm, p, Some(d));
        (self.with_runner(receipt), entries)
    }

    /// Look up the runner only after a bus delivery or pin pulse has released its APIC hold.
    pub(super) fn with_runner(&self, receipt: Receipt<Activity>) -> (r: Receipt<Received>)
        ensures
            spec::at_receiver(r) == receipt,
            r matches Receipt::Taken(d) ==> d.runner matches Some(cpu) ==> cpu < self.cpus(),
    {
        match receipt {
            Receipt::NotNamed => Receipt::NotNamed,
            Receipt::Dropped => Receipt::Dropped,
            Receipt::Taken(activity) => Receipt::Taken(
                Received { activity, runner: self.runner() },
            ),
        }
    }

    /// Counts a dispatch that ran the VP: hv ended it on its own if `interrupted`, else with an
    /// exit for the VMM, after it handled `handled` exits itself.
    pub fn count(&self, interrupted: bool, handled: u32) {
        self.dispatches.add(1);
        if interrupted {
            self.interrupted.add(1);
        } else {
            self.vmm_exits.add(1);
        }
        self.hv_exits.add(handled as u64);
    }

    /// Asserts the VMM's event with vector `vector` for the slot's VP, whatever its status, for the
    /// VP port, whose `mark` of the slot's event words follows: an external interrupt, or an NMI
    /// for vector 2, as hv-spec numbers events. It waits until a dispatch injects it. Nothing
    /// asserts an external interrupt with vector 2, as AssertInterrupt and the VMM's pending
    /// interrupt refuse vectors below 16.
    pub fn assert(&self, vector: u8, Tracked(mark): Tracked<&mut EventProtocol::mark>)
        requires
            old(mark).instance_id() == self.events_id(),
        ensures
            final(mark).instance_id() == self.events_id(),
            final(mark).value().events == old(mark).value().events.insert(
                Event { source: IrqSource::Vmm, vector: vector as nat },
            ),
    {
        let (i, bits) = locate(vector);
        self.events.set(i, bits, Ghost(vector as nat), Tracked(mark));
    }

    /// Asserts `e`, an NMI or an external interrupt, for a dispatch of the slot's VP, which has the
    /// seal of the slot's event words, `seal`, unsealed (`take_unsealed`): the run page's event, or
    /// one that an exit displaced. It waits until a dispatch injects it. An external interrupt with
    /// vector 2 asserts an NMI, as with `assert`. Returns the history's entries for the words that
    /// it found and left: only this event joined them (`gave`). With the seal unsealed, as
    /// `snapshot` has it, the words that it found have every event of an earlier entry, `prev`, if
    /// any, from which no write cleared bits.
    pub fn give(
        &self,
        e: Injection,
        prev: Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            e is Nmi || e is Interrupt,
            prev@ matches Some(p) ==> p.instance_id() == self.events_id(),
            seal.instance_id() == self.events_id(),
            seal.value() is Open,
        ensures
            r@.0.instance_id() == self.events_id(),
            gave(r@.0, r@.1, vector_of(e)),
            r@.1.value().clears == seal.value()->clears,
            prev@ matches Some(p) ==> standing(p.value()) && p.value().clears
                == seal.value()->clears ==> p.value().events.subset_of(r@.0.value().events),
    {
        let ghost first = prev@;
        let vector = vector(e);
        let (i, bits) = locate(vector);
        let r = self.events.give(i, bits, Ghost(vector as nat), prev, Tracked(seal));
        proof {
            if let Some(p) = first {
                if standing(p.value()) && p.value().clears == seal.value()->clears {
                    lemma_events_grown(p.value(), r@.0.value());
                }
            }
        }
        r
    }

    /// The events asserted for the slot's VP, as they all were at one time during the call: whether
    /// an NMI was, and the highest vector of the external interrupts that were, with the history's
    /// entry for that time. The words then stood for the entry's events, and the events that the
    /// call returns show them as a dispatch plans its entry from them (`shows`). The caller has the
    /// seal of the slot's event words, `seal`, unsealed (`take_unsealed`), so no write clears bits
    /// during the call: only `take` does, with the same seal, which counts those writes
    /// (`super::events::protocol`). So the entry has every event of an earlier one, `prev`, from
    /// which no write cleared bits either.
    pub fn snapshot(
        &self,
        prev: Tracked<Option<Entry>>,
        Tracked(seal): Tracked<&EventProtocol::seal>,
    ) -> (r: (Events, Tracked<Entry>))
        requires
            prev@ matches Some(p) ==> p.instance_id() == self.events_id(),
            seal.instance_id() == self.events_id(),
            seal.value() is Open,
        ensures
            r.1@.instance_id() == self.events_id(),
            standing(r.1@.value()),
            r.1@.value().clears == seal.value()->clears,
            reports(r.1@.value().words, r.0.nmi, r.0.interrupt),
            shows(r.1@.value(), r.0.nmi, r.0.interrupt),
            prev@ matches Some(p) ==> standing(p.value()) && p.value().clears
                == seal.value()->clears ==> p.value().events.subset_of(r.1@.value().events),
    {
        let ghost first = prev@;
        let (words, seen) = self.events.snapshot(prev, Tracked(seal));
        proof {
            if let Some(p) = first {
                if standing(p.value()) && p.value().clears == seal.value()->clears {
                    lemma_events_grown(p.value(), seen@.value());
                }
            }
        }
        (Events { nmi: words[NMI] != 0, interrupt: interrupt(&words) }, seen)
    }

    /// A second look at the events asserted for the slot's VP, after `prev`, the history's entry for
    /// a write that left the words, with one read of each word (`EventWords::reread`): whether an
    /// NMI was, and the highest vector of the external interrupts that were, with the entry for the
    /// last read, which has those events (`has`). With the seal of the slot's event words, `seal`,
    /// unsealed, as `snapshot` has it, the events that it returns go no lower than any of `prev`'s,
    /// if no write cleared bits since (`covers`), and the last read's entry has every one of them.
    pub fn reread(&self, prev: Tracked<Entry>, Tracked(seal): Tracked<&EventProtocol::seal>) -> (r:
        (Events, Tracked<Entry>))
        requires
            prev@.instance_id() == self.events_id(),
            seal.instance_id() == self.events_id(),
            seal.value() is Open,
        ensures
            r.1@.instance_id() == self.events_id(),
            standing(r.1@.value()),
            r.1@.value().clears == seal.value()->clears,
            has(r.1@.value(), r.0.nmi, r.0.interrupt),
            standing(prev@.value()) && prev@.value().clears == seal.value()->clears ==> covers(
                prev@.value(),
                r.0.nmi,
                r.0.interrupt,
            ) && prev@.value().events.subset_of(r.1@.value().events),
    {
        let ghost p = prev@;
        let (words, read) = self.events.reread(prev, Tracked(seal));
        let interrupt = interrupt(&words);
        proof {
            lemma_has(words@, read@.value(), interrupt);
            if standing(p.value()) && p.value().clears == seal.value()->clears {
                lemma_covers(p.value(), words@, interrupt);
                lemma_events_grown(p.value(), read@.value());
            }
        }
        (Events { nmi: words[NMI] != 0, interrupt }, read)
    }

    /// Takes `e`, an NMI or an external interrupt that `snapshot` reported, which a dispatch injects,
    /// with the unsealed seal of the slot's event words, `seal`, as `give` has it: no event with its
    /// vector is asserted any more. An external interrupt with vector 2 takes the NMI, as hv-spec
    /// numbers events, the NMI as vector 2: `snapshot` never reports one, as nothing asserts it.
    /// Returns the history's entries for the words that it found and left: only this event left them
    /// (`took`). `planned` is the entry that `snapshot` returned: if this is the first take since,
    /// every event of that entry was still there, `e` among them.
    pub fn take(
        &self,
        e: Injection,
        Tracked(planned): Tracked<Entry>,
        Tracked(seal): Tracked<&mut EventProtocol::seal>,
    ) -> (r: Tracked<(Entry, Entry)>)
        requires
            e is Nmi || e is Interrupt,
            planned.instance_id() == self.events_id(),
            standing(planned.value()),
            old(seal).instance_id() == self.events_id(),
            old(seal).value() is Open,
        ensures
            final(seal).instance_id() == self.events_id(),
            final(seal).value() == (Seal::Open { clears: old(seal).value()->clears + 1 }),
            r@.0.instance_id() == self.events_id(),
            took(r@.0, r@.1, vector_of(e)),
            r@.1.value().clears == final(seal).value()->clears,
            planned.value().clears == old(seal).value()->clears
                ==> planned.value().events.subset_of(r@.0.value().events),
    {
        let vector = vector(e);
        let (i, bits) = locate(vector);
        self.events.unset(i, bits, Ghost(vector as nat), Tracked(planned), Tracked(seal))
    }
}

} // verus!
