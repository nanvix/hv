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
//! vector, which wait there until a dispatch injects them, whatever the VP's status, and the VP's
//! run counters.

use alloc::vec::Vec;
use hv_intrinsics::cpu::pause;
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref, ptr_ref};
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use hv_virt::event::Injection;

use super::Records;
use super::protocol::RunProtocol;
#[cfg(verus_only)]
use super::protocol::{Status, Word};
use crate::child::Events;
#[cfg(verus_only)]
use spec::{below, decode, valid};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
pub(super) mod tests;

verus! {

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
/// takes the token.
pub type ShutRecord<R, M> = RunProtocol::shut<R, M>;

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

struct_with_invariants! {
    /// A word that any CPU reads and changes, which no proof reads: a count, or a set of bits.
    struct Plain {
        value: AtomicU64<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on value is (v: u64, g: ()) {
            true
        }
    }
}

impl Plain {
    fn new() -> Self {
        Plain { value: AtomicU64::new(Ghost(()), 0, Tracked(())) }
    }

    fn get(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => load(); ghost g => {})
    }

    /// Adds `n`, wrapping around.
    fn add(&self, n: u64) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_add_wrapping(n); ghost g => {});
    }

    /// Sets the bits of `bits`.
    fn set(&self, bits: u64) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_or(bits); ghost g => {});
    }

    /// Clears the bits of `bits`.
    fn unset(&self, bits: u64) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => fetch_and(!bits); ghost g => {});
    }

    fn clear(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.value => store(0); ghost g => {});
    }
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

struct_with_invariants! {
    /// A VP slot, with the events asserted for its VP, and the VP's run counters, which only its
    /// dispatches change.
    pub struct Slot<R, M: Records<R>> {
        // The macro expands the placeholders into the invariant's predicate type.
        #[allow(clippy::type_complexity)]
        word: AtomicU64<_, WordToken<R, M>, _>,
        /// Whether an NMI is asserted for the VP: 1 if so, else 0.
        nmi: Plain,
        /// The external interrupts asserted for the VP: vector `v` is bit `v % 64` of word
        /// `v / 64`.
        vectors: [Plain; 4],
        dispatches: Plain,
        vmm_exits: Plain,
        interrupted: Plain,
        hv_exits: Plain,
        // Only ghost code reads them, and plain builds erase ghost code.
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
            self.cpus@ <= MAX_CPUS
        }

        invariant on word with (instance, key, cpus) is (v: u64, g: WordToken<R, M>) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == key@
            &&& valid(v)
            &&& g.value() == decode(v)
            &&& below(v, cpus@)
        }
    }
}

/// The ownership of a VP's record: the partition calls' while they set the VP up or hold it, or a
/// dispatching CPU's.
pub struct Claim<R, M: Records<R>> {
    frame: u64,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    holder: Tracked<RunProtocol::holder<R, M>>,
    #[allow(dead_code)]
    record: Tracked<PointsTo<R>>,
}

/// The slots with keys 0 to `n - 1`, all empty, under one run-owner protocol, for VPs that run on
/// the CPUs below `cpus`.
pub fn slots<R, M: Records<R>>(n: u64, cpus: Ghost<nat>) -> (s: Vec<Slot<R, M>>)
    requires
        cpus@ <= MAX_CPUS,
    ensures
        s.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] s[k].key() == k,
        forall|k: int| 0 <= k < n ==> #[trigger] s[k].cpus() == cpus@,
{
    let ghost keys = Set::<nat>::range(0, n as nat);
    let tracked (Tracked(instance), Tracked(words), _, _) = RunProtocol::Instance::initialize(
        keys,
        Map::tracked_empty(),
    );
    proof {
        broadcast use vstd::set_lib::range_set_properties;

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
            forall|j: nat|
                k <= j < n ==> #[trigger] words.dom().contains(j) && words[j] == (Word {
                    frame: 0,
                    status: Status::Empty,
                }),
            forall|j: int| 0 <= j < k ==> #[trigger] s[j].key() == j,
            forall|j: int| 0 <= j < k ==> #[trigger] s[j].cpus() == cpus@,
        decreases n - k,
    {
        proof {
            assert(words.dom().contains(k as nat));
            assert(0u64 & 0xfff == 0 && 0u64 & 0x000f_ffff_ffff_f000u64 == 0 && 0u64
                & 0xfff0_0000_0000_0000u64 == 0) by (bit_vector);
        }
        let tracked token = words.remove(k as nat);
        let key = Ghost(k as nat);
        let instance = Tracked(instance.clone());
        let word = AtomicU64::new(Ghost((instance, key, cpus)), EMPTY, Tracked(token));
        s.push(
            Slot {
                word,
                nmi: Plain::new(),
                vectors: [Plain::new(), Plain::new(), Plain::new(), Plain::new()],
                dispatches: Plain::new(),
                vmm_exits: Plain::new(),
                interrupted: Plain::new(),
                hv_exits: Plain::new(),
                instance,
                key,
                cpus,
            },
        );
        k += 1;
    }
    s
}

impl<R, M: Records<R>> Claim<R, M> {
    /// The claim owns the record at the address that its slot's word names.
    pub closed spec fn wf(&self) -> bool {
        &&& self.holder@.value().frame == self.frame as nat
        &&& self.frame & !FRAME == 0
        &&& self.record@.ptr() == M::page::<R>(self.frame as nat)
        &&& self.record@.is_init()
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
            *r == old(self).record(),
            *final(r) == final(self).record(),
    {
        let ptr = M::exec_page::<R>(self.frame);
        ptr_mut_ref(ptr, Tracked(self.record.borrow_mut()))
    }
}

impl<R, M: Records<R>> Slot<R, M> {
    pub closed spec fn key(&self) -> nat {
        self.key@
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The CPUs that may run the slot's VP: those below it.
    pub closed spec fn cpus(&self) -> nat {
        self.cpus@
    }

    /// `claim` is this slot's.
    pub open spec fn owns(&self, claim: Claim<R, M>) -> bool {
        &&& claim.wf()
        &&& claim.instance_id() == self.instance_id()
        &&& claim.key() == self.key()
    }

    /// `t` is the token of this slot's shut-down VP (`park_shut`).
    pub open spec fn redeems(&self, t: ShutRecord<R, M>) -> bool {
        &&& t.instance_id() == self.instance_id()
        &&& t.key() == self.key()
    }

    /// Creates a VP in this slot, for a partition in setup, with its record at physical address
    /// `frame`, which `record` owns, and with no events asserted and no runs counted. The slot
    /// must be empty, or `record` comes back. The caller owns the new VP's record until it parks
    /// it, as finalizing the partition does.
    pub fn create(&self, frame: u64, record: Tracked<PointsTo<R>>) -> (r: Result<
        Claim<R, M>,
        Tracked<PointsTo<R>>,
    >)
        requires
            frame != 0,
            frame & !FRAME == 0,
            record@.ptr() == M::page::<R>(frame as nat),
            record@.is_init(),
        ensures
            match r {
                Ok(c) => {
                    &&& self.owns(c)
                    &&& c.frame() == frame
                    &&& c.status() is Setup
                    &&& c.record() == record@.value()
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
        let result =
            atomic_with_ghost!(
            &self.word => compare_exchange(EMPTY, new);
            returning result;
            ghost g => {
                if result is Ok {
                    let tracked (Tracked(w), Tracked(h)) = self.instance.borrow().create(
                        self.key@,
                        frame as nat,
                        g,
                    );
                    g = w;
                    holder = Some(h);
                }
            }
        );
        match result {
            Ok(_) => {
                self.nmi.clear();
                self.vectors[0].clear();
                self.vectors[1].clear();
                self.vectors[2].clear();
                self.vectors[3].clear();
                self.dispatches.clear();
                self.vmm_exits.clear();
                self.interrupted.clear();
                self.hv_exits.clear();
                Ok(Claim { frame, holder: Tracked(holder.tracked_unwrap()), record })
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
            r matches Ok(c) ==> self.owns(c) && c.status() is Held && M::parked(c.record()),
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
                let tracked mut taken: Option<(RunProtocol::holder<R, M>, PointsTo<R>)> = None;
                let result =
                    atomic_with_ghost!(
                    &self.word => compare_exchange(v, held);
                    returning result;
                    ghost g => {
                        if result is Ok {
                            let tracked (Tracked(w), Tracked(h), _, Tracked(perm)) =
                                self.instance.borrow().hold(self.key@, g);
                            g = w;
                            taken = Some((h, perm));
                        }
                    }
                );
                if result.is_ok() {
                    let tracked (h, perm) = taken.tracked_unwrap();
                    return Ok(Claim { frame, holder: Tracked(h), record: Tracked(perm) });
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
                let tracked (Tracked(w), Tracked(h)) = self.instance.borrow().run(
                    self.key@,
                    cpu as nat,
                    g,
                    holder,
                );
                g = w;
                next = Some(h);
            }
        );
        Claim { frame: claim.frame, holder: Tracked(next.tracked_unwrap()), record: claim.record }
    }

    /// Parks the record of the VP that `claim` owns: the VP is idle in a finalized partition.
    pub fn park(&self, claim: Claim<R, M>)
        requires
            self.owns(claim),
            M::parked(claim.record()),
    {
        proof {
            use_type_invariant(self);
        }
        let new = word(claim.frame, IDLE);
        let tracked holder = claim.holder.get();
        let tracked record = claim.record.get();
        atomic_with_ghost!(
            &self.word => store(new);
            ghost g => {
                g = self.instance.borrow().park(self.key@, record, g, holder, record);
            }
        );
    }

    /// Parks the record of the VP that `claim` owns, which a triple fault shut down, and returns
    /// the VP's token: no dispatch takes the VP (`hold` reports `Observed::Shutdown`), and only
    /// the token's holder holds it again (`hold_shut`), for the record parked here.
    pub fn park_shut(&self, claim: Claim<R, M>) -> (t: Tracked<ShutRecord<R, M>>)
        requires
            self.owns(claim),
            M::parked(claim.record()),
        ensures
            self.redeems(t@),
            t@.value() == (claim.frame() as nat, claim.record()),
    {
        proof {
            use_type_invariant(self);
        }
        let new = word(claim.frame, SHUT);
        let tracked holder = claim.holder.get();
        let tracked record = claim.record.get();
        let tracked mut token: Option<ShutRecord<R, M>> = None;
        atomic_with_ghost!(
            &self.word => store(new);
            ghost g => {
                let tracked (Tracked(w), Tracked(s)) = self.instance.borrow().park_shut(
                    self.key@,
                    record,
                    g,
                    holder,
                    record,
                );
                g = w;
                token = Some(s);
            }
        );
        Tracked(token.tracked_unwrap())
    }

    /// Holds the slot's VP, which a triple fault shut down and `park_shut` parked with token `t`,
    /// and takes the record that it parked. Only the token's holder holds a shut-down VP, so
    /// nothing else changes the slot's word, and the hold doesn't wait.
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
            M::parked(c.record()),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost token = t@;
        let tracked mut kept = Some(t.get());
        loop
            invariant
                self.wf(),
                self.redeems(token),
                token == t@,
                kept == Some(token),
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
                        let tracked (Tracked(w), Tracked(h), _, Tracked(perm)) =
                            self.instance.borrow().hold_shut(self.key@, g, s);
                        g = w;
                        taken = Some((h, perm));
                    }
                }
            );
            if result.is_ok() {
                let tracked (h, perm) = taken.tracked_unwrap();
                return Claim { frame, holder: Tracked(h), record: Tracked(perm) };
            }
            pause();
        }
    }

    /// Deletes the VP that `claim` set up or holds, and returns its record's address and the
    /// record, whose frames the caller releases.
    pub fn discard(&self, claim: Claim<R, M>) -> (r: (u64, Tracked<PointsTo<R>>))
        requires
            self.owns(claim),
            claim.status() is Setup || claim.status() is Held,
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
        atomic_with_ghost!(
            &self.word => store(EMPTY);
            ghost g => {
                g = self.instance.borrow().discard(self.key@, g, holder);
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

    /// Asserts an NMI for the slot's VP, whatever its status: it waits until a dispatch injects
    /// it.
    pub fn assert_nmi(&self) {
        self.nmi.set(1);
    }

    /// Asserts external interrupt `vector` for the slot's VP, whatever its status: it waits until
    /// a dispatch injects it.
    pub fn assert_interrupt(&self, vector: u8) {
        self.vectors[(vector / 64) as usize].set(1u64 << (vector % 64));
    }

    /// The events asserted for the slot's VP: whether an NMI is, and the highest vector of the
    /// external interrupts that are.
    pub fn events(&self) -> Events {
        Events { nmi: self.nmi.get() != 0, interrupt: self.highest() }
    }

    /// The highest vector of the external interrupts asserted for the slot's VP.
    fn highest(&self) -> Option<u8> {
        let mut word: usize = 4;
        while word > 0
            invariant
                word <= 4,
            decreases word,
        {
            word -= 1;
            let bits = self.vectors[word].get();
            if bits != 0 {
                proof {
                    vstd::std_specs::bits::axiom_u64_leading_zeros(bits);
                }
                return Some((word * 64 + 63 - bits.leading_zeros() as usize) as u8);
            }
        }
        None
    }

    /// Takes `e`, an event that `events` reported, which a dispatch injects: it's no longer
    /// asserted.
    pub fn take(&self, e: Injection) {
        match e {
            Injection::Nmi => self.nmi.clear(),
            Injection::Interrupt { vector } => {
                self.vectors[(vector / 64) as usize].unset(1u64 << (vector % 64));
            },
            _ => {},
        }
    }
}

} // verus!
