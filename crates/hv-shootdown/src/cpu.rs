// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each CPU's side of the protocol: the word that it publishes, which unmaps read, and its own
//! state, which only it changes, through its dispatches.

use alloc::vec::Vec;
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(test)]
mod tests;

use crate::Shootdown;
use crate::partition::Generation;
use crate::protocol::ShootdownProtocol;
#[cfg(verus_keep_ghost)]
use crate::protocol::{Local, Phase};
use crate::words;
#[cfg(verus_keep_ghost)]
use crate::words::{MAX_GENERATION, MAX_PARTITION};

verus! {

struct_with_invariants! {
    /// A CPU's published words: the partition that it dispatches, with the generation that it
    /// last flushed for it, and the purge round that it read before its latest purge.
    pub struct Words {
        pub(crate) word: AtomicU64<_, ShootdownProtocol::word, _>,
        pub(crate) purged: AtomicU64<_, ShootdownProtocol::purged, _>,
        // Only ghost code reads them, and plain builds erase ghost code.
        #[allow(dead_code)]
        pub(crate) instance: Tracked<ShootdownProtocol::Instance>,
        #[allow(dead_code)]
        pub(crate) cpu: Ghost<nat>,
    }

    #[verifier::type_invariant]
    pub(crate) open spec fn wf(&self) -> bool {
        invariant on word with (instance, cpu) is (v: u64, g: ShootdownProtocol::word) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == cpu@
            &&& g.value() == words::word_of(v)
        }

        invariant on purged with (instance, cpu) is (v: u64, g: ShootdownProtocol::purged) {
            &&& g.instance_id() == instance@.id()
            &&& g.key() == cpu@
            &&& g.value() == v as nat
        }
    }
}

impl Words {
    /// A CPU's words before it first dispatches, which hold the tokens `word` and `purged`.
    pub(crate) fn new(
        Tracked(word): Tracked<ShootdownProtocol::word>,
        Tracked(purged): Tracked<ShootdownProtocol::purged>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
    ) -> (r: Words)
        requires
            word.instance_id() == instance.id(),
            purged.instance_id() == instance.id(),
            purged.key() == word.key(),
            word.value() == words::word_of(0),
            purged.value() == 0,
        ensures
            r.cpu() == word.key(),
            r.instance_id() == instance.id(),
    {
        let cpu = Ghost(word.key());
        let instance = Tracked(instance);
        Words {
            word: AtomicU64::new(Ghost((instance, cpu)), 0, Tracked(word)),
            purged: AtomicU64::new(Ghost((instance, cpu)), 0, Tracked(purged)),
            instance,
            cpu,
        }
    }

    /// The CPU whose words these are.
    pub open(crate) spec fn cpu(&self) -> nat {
        self.cpu@
    }

    pub open(crate) spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }
}

/// The partition is closed: its retirement has begun, so the CPU must dispatch another one.
#[derive(Debug, PartialEq, Eq)]
pub struct Closed;

/// The processor's TLB, as far as the protocol needs it.
pub trait Tlb {
    /// What the processor may cache: pairs of a partition whose translations it may cache, and
    /// the nested root under which it caches them (VMX: the EPTRTA that tags them).
    spec fn cached(&self) -> Set<(nat, u64)>;

    /// Invalidates every translation that the processor caches under nested root `root`: INVEPT,
    /// single context, with root's EPT pointer.
    fn flush(&mut self, root: u64)
        ensures
            final(self).cached() == old(self).cached().filter(|e: (nat, u64)| e.1 != root),
    ;

    /// Invalidates every translation that the processor caches: INVEPT, all contexts.
    fn flush_all(&mut self)
        ensures
            final(self).cached() == Set::<(nat, u64)>::empty(),
    ;
}

/// A CPU's own state in the protocol, which only the CPU changes: what it dispatches, the
/// generation that it last flushed for each partition, and the nested root that it took last for
/// each partition, under which its processor caches the partition's translations.
pub struct Dispatcher {
    flushed: Vec<u64>,
    roots: Vec<u64>,
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<Option<ShootdownProtocol::local>>,
    #[allow(dead_code)]
    instance: Tracked<ShootdownProtocol::Instance>,
}

impl Dispatcher {
    /// The dispatcher of the CPU whose state token `local` holds, before the CPU first
    /// dispatches. It can dispatch the partition identifiers below `ids`.
    pub(crate) fn new(
        Tracked(local): Tracked<ShootdownProtocol::local>,
        Tracked(instance): Tracked<ShootdownProtocol::Instance>,
        ids: u16,
    ) -> (r: Dispatcher)
        requires
            local.instance_id() == instance.id(),
            local.value() == Local::idle(),
            ids <= MAX_PARTITION + 1,
        ensures
            r.wf(),
            r.cpu() == local.key(),
            r.local() == Local::idle(),
            r.ids() == ids,
            r.instance_id() == instance.id(),
    {
        let mut flushed: Vec<u64> = Vec::with_capacity(ids as usize);
        let mut roots: Vec<u64> = Vec::with_capacity(ids as usize);
        let mut p: u16 = 0;
        while p < ids
            invariant
                p <= ids,
                flushed.len() == p,
                roots.len() == p,
                forall|q: int| 0 <= q < p ==> #[trigger] flushed[q] == 0,
            decreases ids - p,
        {
            flushed.push(0);
            roots.push(0);
            p += 1;
        }
        let tracked local = Some(local);
        Dispatcher { flushed, roots, token: Tracked(local), instance: Tracked(instance) }
    }

    /// The dispatcher holds its CPU's state, mirrors the generations that the CPU flushed, and
    /// has a root for each partition identifier, the one that the CPU dispatches among them.
    pub closed spec fn wf(&self) -> bool {
        &&& self.token@ is Some
        &&& self.token@->0.instance_id() == self.instance@.id()
        &&& self.flushed.len() <= MAX_PARTITION + 1
        &&& self.roots.len() == self.flushed.len()
        &&& forall|p: int|
            #![trigger self.flushed[p]]
            0 <= p < self.flushed.len() ==> self.flushed[p] == self.local().flushed_gen(p as nat)
                && self.flushed[p] <= MAX_GENERATION
        &&& self.local().phase.partition() matches Some(p) ==> p < self.flushed.len()
    }

    /// The nested root that the CPU took last for partition `p` (`adopt`), under which its
    /// processor caches p's translations.
    pub closed spec fn root(&self, p: nat) -> u64 {
        self.roots[p as int]
    }

    /// The processor caches, of what `cached` holds, only translations of partitions that the
    /// CPU's state says it may cache, under the generation that it flushed for each, and only
    /// under the root that the CPU took for each.
    pub closed spec fn covers(&self, cached: Set<(nat, u64)>) -> bool {
        forall|e: (nat, u64)| #[trigger]
            cached.contains(e) ==> {
                &&& self.local().tlb.contains((e.0, self.local().flushed_gen(e.0)))
                &&& e.0 < self.roots.len()
                &&& e.1 == self.roots[e.0 as int]
            }
    }

    /// The CPU.
    pub closed spec fn cpu(&self) -> nat {
        self.token@->0.key()
    }

    /// The CPU's state.
    pub closed spec fn local(&self) -> Local {
        self.token@->0.value()
    }

    /// How many partition identifiers the CPU can dispatch: those below it.
    pub closed spec fn ids(&self) -> nat {
        self.flushed.len() as nat
    }

    pub closed spec fn instance_id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// Takes `root` as partition `p`'s nested root, before the CPU enters a block of p's with it:
    /// the processor may then cache p's translations under it. If the CPU took another root for
    /// `p` before, the processor first drops what it caches under that one, so that it caches p's
    /// translations under one root alone, the one that the CPU's flushes of `p` name.
    pub fn adopt(&mut self, p: u16, root: u64, tlb: &mut impl Tlb)
        requires
            old(self).wf(),
            (p as nat) < old(self).ids(),
            old(self).covers(old(tlb).cached()),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).local() == old(self).local(),
            final(self).root(p as nat) == root,
            forall|q: nat|
                q < old(self).ids() && q != p ==> #[trigger] final(self).root(q) == old(self).root(
                    q,
                ),
            final(self).covers(final(tlb).cached()),
    {
        let taken = self.roots[p as usize];
        if taken != root {
            tlb.flush(taken);
            self.roots.set(p as usize, root);
        }
    }

    /// Dispatches partition `p`, whose generation word is `generation`: publishes it, then
    /// checks its generation and enters it, as [`Dispatcher::refresh`] does. It fails if the
    /// partition is closed, and the CPU must then dispatch another one.
    pub fn dispatch(
        &mut self,
        words: &Words,
        p: u16,
        generation: &Generation,
        tlb: &mut impl Tlb,
    ) -> (r: Result<(), Closed>)
        requires
            old(self).wf(),
            (p as nat) < old(self).ids(),
            words.cpu() == old(self).cpu(),
            words.instance_id() == old(self).instance_id(),
            generation.partition() == p as nat,
            generation.instance_id() == old(self).instance_id(),
            old(self).covers(old(tlb).cached()),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            forall|q: nat| #[trigger] final(self).root(q) == old(self).root(q),
            final(self).local().phase.partition() == Some(p as nat),
            final(self).covers(final(tlb).cached()),
            r is Ok ==> {
                &&& final(self).local().phase == (Phase::Inside { p: p as nat })
                &&& final(self).covers(
                    final(tlb).cached().insert((p as nat, final(self).root(p as nat))),
                )
            },
    {
        self.publish(words, p);
        self.refresh(words, p, generation, tlb)
    }

    /// Checks the generation of partition `p`, which the CPU dispatches, before the CPU enters or
    /// re-enters it, as after every exit or kick. If the CPU is behind, it flushes p's
    /// translations first, under the root that it took for `p`, and shows the generation in its
    /// word. Then the processor may cache p's translations again, under that root (`covers` with
    /// `p` and its root). It fails if the partition is closed.
    pub fn refresh(
        &mut self,
        words: &Words,
        p: u16,
        generation: &Generation,
        tlb: &mut impl Tlb,
    ) -> (r: Result<(), Closed>)
        requires
            old(self).wf(),
            (p as nat) < old(self).ids(),
            old(self).local().phase.partition() == Some(p as nat),
            words.cpu() == old(self).cpu(),
            words.instance_id() == old(self).instance_id(),
            generation.partition() == p as nat,
            generation.instance_id() == old(self).instance_id(),
            old(self).covers(old(tlb).cached()),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            forall|q: nat| #[trigger] final(self).root(q) == old(self).root(q),
            final(self).local().phase.partition() == Some(p as nat),
            final(self).covers(final(tlb).cached()),
            r is Ok ==> {
                &&& final(self).local().phase == (Phase::Inside { p: p as nat })
                &&& final(self).covers(
                    final(tlb).cached().insert((p as nat, final(self).root(p as nat))),
                )
            },
    {
        proof {
            use_type_invariant(generation);
        }
        let ghost c = self.cpu();
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        let w =
            atomic_with_ghost!(
            &generation.word => load();
            returning w;
            ghost g => {
                if !words::closed_of(w) {
                    next = Some(self.instance.borrow().check(c, p as nat, &g.0, &g.1, local));
                } else {
                    next = Some(local);
                }
            }
        );
        self.token = Tracked(next);
        let (g, closed) = words::read_generation(w);
        if closed {
            return Err(Closed);
        }
        if self.flushed[p as usize] < g {
            tlb.flush(self.roots[p as usize]);
            self.flush(words, p, g, &*tlb);
        }
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked local = self.instance.borrow().enter(c, p as nat, g as nat, local);
        let tracked local = Some(local);
        self.token = Tracked(local);
        Ok(())
    }

    /// Purges the whole TLB, as a retirement's purge round asks: reads the last purge round
    /// issued, has the processor invalidate every translation (INVEPT, all contexts), and then
    /// shows the round that it read. A CPU inside a partition may go on running it: the processor
    /// may cache the partition's translations again, under the root that the CPU took for it
    /// (`covers` with the partition and its root).
    pub fn purge(&mut self, shootdown: &Shootdown, words: &Words, tlb: &mut impl Tlb)
        requires
            old(self).wf(),
            words.cpu() == old(self).cpu(),
            words.instance_id() == old(self).instance_id(),
            shootdown.instance_id() == old(self).instance_id(),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            forall|q: nat| #[trigger] final(self).root(q) == old(self).root(q),
            final(self).local().phase == old(self).local().phase,
            final(self).covers(final(tlb).cached()),
            final(self).local().phase matches Phase::Inside { p } ==> final(self).covers(
                final(tlb).cached().insert((p, final(self).root(p))),
            ),
    {
        proof {
            use_type_invariant(shootdown);
            use_type_invariant(words);
        }
        let ghost c = self.cpu();
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        let round =
            atomic_with_ghost!(
            &shootdown.rounds => load();
            ghost g => {
                next = Some(self.instance.borrow().begin_purge(c, &g, local));
            }
        );
        self.token = Tracked(next);
        tlb.flush_all();
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        atomic_with_ghost!(
            &words.purged => store(round);
            ghost shown => {
                let tracked (Tracked(purged), Tracked(local)) = self.instance.borrow().purge(
                    c,
                    shown,
                    local,
                );
                shown = purged;
                next = Some(local);
            }
        );
        self.token = Tracked(next);
    }

    /// Publishes that the CPU dispatches partition `p`.
    fn publish(&mut self, words: &Words, p: u16)
        requires
            old(self).wf(),
            (p as nat) < old(self).ids(),
            words.cpu() == old(self).cpu(),
            words.instance_id() == old(self).instance_id(),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).roots@ == old(self).roots@,
            final(self).local() == (Local {
                phase: Phase::Published { p: p as nat },
                ..old(self).local()
            }),
    {
        proof {
            use_type_invariant(words);
        }
        let ghost c = self.cpu();
        let w = words::cpu_word(p, self.flushed[p as usize]);
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        atomic_with_ghost!(
            &words.word => store(w);
            ghost shown => {
                let tracked (Tracked(word), Tracked(local)) = self.instance.borrow().publish(
                    c,
                    p as nat,
                    shown,
                    local,
                );
                shown = word;
                next = Some(local);
            }
        );
        self.token = Tracked(next);
    }

    /// Flushes partition `p`'s translations at generation `g`, which the CPU read, once the
    /// processor has dropped them all (`tlb` holds none of them), and shows `g` in the CPU's word.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn flush(&mut self, words: &Words, p: u16, g: u64, tlb: &impl Tlb)
        requires
            old(self).wf(),
            (p as nat) < old(self).ids(),
            old(self).local().phase == (Phase::Checked { p: p as nat, g: g as nat }),
            g <= MAX_GENERATION,
            words.cpu() == old(self).cpu(),
            words.instance_id() == old(self).instance_id(),
            forall|r: u64| !tlb.cached().contains((p as nat, r)),
        ensures
            final(self).wf(),
            final(self).cpu() == old(self).cpu(),
            final(self).ids() == old(self).ids(),
            final(self).instance_id() == old(self).instance_id(),
            final(self).roots@ == old(self).roots@,
            final(self).local() == old(self).local().flush(p as nat, g as nat),
    {
        proof {
            use_type_invariant(words);
        }
        let ghost c = self.cpu();
        let w = words::cpu_word(p, g);
        let tracked local = self.token.borrow_mut().tracked_take();
        let tracked mut next = None;
        atomic_with_ghost!(
            &words.word => store(w);
            ghost shown => {
                let tracked (Tracked(word), Tracked(local)) = self.instance.borrow().flush(
                    c,
                    p as nat,
                    g as nat,
                    shown,
                    local,
                );
                shown = word;
                next = Some(local);
            }
        );
        self.token = Tracked(next);
        self.flushed[p as usize] = g;
    }
}

} // verus!
