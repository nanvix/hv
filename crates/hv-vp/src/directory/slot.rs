// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP slots and the claims on their records, over the run-owner protocol.
//!
//! A slot's word holds the physical address of the VP's record and the VP's status: `EMPTY`,
//! `SETUP`, `IDLE`, `HELD`, or `RUNNING + c` for CPU `c`. Each change of the word is one atomic
//! compare-and-swap or store, which takes the protocol's matching step, so the word always shows
//! the slot's status in the protocol. A claim is the ownership of a record: whoever changes an
//! owned slot's word holds its claim, and the record parks in the slot while the VP is idle.

use alloc::vec::Vec;
use hv_intrinsics::cpu::pause;
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref};
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::Records;
use super::protocol::RunProtocol;
#[cfg(verus_only)]
use super::protocol::{Status, Word};
#[cfg(verus_only)]
use spec::{decode, valid};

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
    /// A VP slot.
    pub struct Slot<R, M: Records<R>> {
        // The macro expands the placeholders into the invariant's predicate type.
        #[allow(clippy::type_complexity)]
        word: AtomicU64<_, WordToken<R, M>, _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<RunProtocol::Instance<R, M>>,
        #[allow(dead_code)]
        key: Ghost<nat>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on word with (instance, key) is (v: u64, g: WordToken<R, M>) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == key@
            &&& valid(v)
            &&& g.value() == decode(v)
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

/// The slots with keys 0 to `n - 1`, all empty, under one run-owner protocol.
pub fn slots<R, M: Records<R>>(n: u64) -> (s: Vec<Slot<R, M>>)
    ensures
        s.len() == n,
        forall|k: int| 0 <= k < n ==> #[trigger] s[k].key() == k,
{
    let ghost keys = Set::<nat>::range(0, n as nat);
    let tracked (Tracked(instance), Tracked(words), _) = RunProtocol::Instance::initialize(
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
            words.instance_id() == instance.id(),
            forall|j: nat|
                k <= j < n ==> #[trigger] words.dom().contains(j) && words[j] == (Word {
                    frame: 0,
                    status: Status::Empty,
                }),
            forall|j: int| 0 <= j < k ==> #[trigger] s[j].key() == j,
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
        let word = AtomicU64::new(Ghost((instance, key)), EMPTY, Tracked(token));
        s.push(Slot { word, instance, key });
        k += 1;
    }
    s
}

impl<R, M: Records<R>> Claim<R, M> {
    /// The claim owns the record at the address that its slot's word names.
    pub closed spec fn wf(&self) -> bool {
        &&& self.holder@.value().frame == self.frame as nat
        &&& self.frame & !FRAME == 0
        &&& self.record@.ptr() == M::address(self.frame as nat)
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
        let ptr = M::exec_address(self.frame);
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

    /// `claim` is this slot's.
    pub open spec fn owns(&self, claim: Claim<R, M>) -> bool {
        &&& claim.wf()
        &&& claim.instance_id() == self.instance_id()
        &&& claim.key() == self.key()
    }

    /// Creates a VP in this slot, for a partition in setup, with its record at physical address
    /// `frame`, which `record` owns. The slot must be empty, or `record` comes back. The caller
    /// owns the new VP's record until it parks it, as finalizing the partition does.
    pub fn create(&self, frame: u64, record: Tracked<PointsTo<R>>) -> (r: Result<
        Claim<R, M>,
        Tracked<PointsTo<R>>,
    >)
        requires
            frame != 0,
            frame & !FRAME == 0,
            record@.ptr() == M::address(frame as nat),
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
            Ok(_) => Ok(Claim { frame, holder: Tracked(holder.tracked_unwrap()), record }),
            Err(_) => Err(record),
        }
    }

    /// Holds the slot's VP once it's idle, and takes its record, waiting while another caller
    /// holds it. If the slot has no idle VP, it says what it has instead.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn hold(&self) -> (r: Result<Claim<R, M>, Observed>)
        ensures
            r matches Ok(c) ==> self.owns(c) && c.status() is Held && M::parked(c.record()),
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
            } else if status != HELD {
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
            cpu < MAX_CPUS,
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

    /// Deletes the VP that `claim` set up or holds, and returns its record's address and the
    /// record, whose frames the caller releases.
    pub fn discard(&self, claim: Claim<R, M>) -> (r: (u64, Tracked<PointsTo<R>>))
        requires
            self.owns(claim),
            claim.status() is Setup || claim.status() is Held,
        ensures
            r.0 == claim.frame(),
            r.1@.ptr() == M::address(claim.frame() as nat),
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
}

} // verus!
