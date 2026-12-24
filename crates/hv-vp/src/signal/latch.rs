// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A CPU's latch of the INIT and SIPI signals for its root vCPU, and the loop in which a CPU parks
//! while its root vCPU waits for a SIPI. Any CPU latches a signal, and the CPU itself takes the
//! signals at its next safe point, through the latch's one `Taker`. One atomic word holds a
//! `Pending`: bit 9 for an INIT, bit 8 for a SIPI, and the SIPI's vector in bits 7:0. Latching is
//! a compare-and-swap loop, so the signals that reach a CPU are summarized in the order in which
//! the swaps succeed.
//!
//! The latch follows the `LatchProtocol` state machine: its word always holds the summary of the
//! signals latched since the latest take, so each take returns the summary of exactly those, and
//! the taker takes every signal once, in the order of the swaps. With the summary theorem
//! (`signal::proofs::lemma_summary`), a parked CPU leaves its root vCPU as the signals that it
//! took leave it, one after another.

use vstd::atomic_ghost::{AtomicBool, AtomicU32};
use vstd::atomic_with_ghost;
use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::signal::ApSignal;

#[cfg(verus_only)]
use super::{CODE_ATTRIBUTES, Init, SEGMENT_ATTRIBUTES};
use super::{Local, Next, Pending, apply};

#[cfg(verus_keep_ghost)]
mod proofs;
mod protocol;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

pub use protocol::LatchProtocol;

#[cfg(verus_only)]
use super::spec::{run, summary};

verus! {

/// The latch word's INIT bit.
pub const INIT: u32 = 0x200;

/// The latch word's SIPI bit, under which bits 7:0 hold the SIPI's vector.
pub const SIPI: u32 = 0x100;

impl Pending {
    /// The latch word that holds `self`.
    pub open spec fn spec_word(self) -> u32 {
        (if self.init {
            INIT
        } else {
            0
        }) | match self.sipi {
            Some(vector) => SIPI | vector as u32,
            None => 0,
        }
    }

    #[verifier::when_used_as_spec(spec_word)]
    pub fn word(self) -> (w: u32)
        ensures
            w == self.word(),
    {
        let init = if self.init {
            INIT
        } else {
            0
        };
        let sipi = match self.sipi {
            Some(vector) => SIPI | vector as u32,
            None => 0,
        };
        init | sipi
    }

    /// The signals that latch word `w` holds.
    pub open spec fn spec_from_word(w: u32) -> Pending {
        Pending {
            init: w & INIT != 0,
            sipi: if w & SIPI != 0 {
                Some((w & 0xff) as u8)
            } else {
                None
            },
        }
    }

    #[verifier::when_used_as_spec(spec_from_word)]
    pub fn from_word(w: u32) -> (p: Pending)
        ensures
            p == Pending::from_word(w),
    {
        proof {
            assert(w & 0xff <= 0xff) by (bit_vector);
        }
        Pending {
            init: w & INIT != 0,
            sipi: if w & SIPI != 0 {
                Some((w & 0xff) as u8)
            } else {
                None
            },
        }
    }
}

/// The tokens that the latch's word holds.
type Word = (LatchProtocol::log, LatchProtocol::pending);

struct_with_invariants! {
    /// A CPU's latch of the INIT and SIPI signals for its root vCPU.
    pub struct Latch {
        word: AtomicU32<_, Word, _>,
        /// Whether the latch's taker is out; until it is, the latch holds its token.
        taker: AtomicBool<_, Option<LatchProtocol::taken>, _>,
        // Only ghost code reads it, and plain builds erase ghost code.
        #[allow(dead_code)]
        instance: Tracked<LatchProtocol::Instance>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on word with (instance) is (v: u32, g: Word) {
            &&& g.0.instance_id() == instance@.id()
            &&& g.1.instance_id() == instance@.id()
            &&& v == summary(g.1.value()).word()
        }

        invariant on taker with (instance) is (v: bool, g: Option<LatchProtocol::taken>) {
            &&& v == g is None
            &&& g is Some ==> (g->0).instance_id() == instance@.id()
        }
    }
}

/// The right to take a latch's signals, which only the latch's CPU holds: the latch hands it out
/// once (`Latch::taker`).
pub struct Taker<'a> {
    latch: &'a Latch,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    token: Tracked<LatchProtocol::taken>,
}

impl Latch {
    /// A latch that holds no signals, with its taker in.
    pub const fn new() -> Latch {
        let tracked (Tracked(instance), Tracked(log), Tracked(pending), Tracked(taken), _) =
            LatchProtocol::Instance::initialize();
        let instance = Tracked(instance);
        proof {
            proofs::lemma_none_word();
        }
        let word = AtomicU32::new(Ghost(instance), 0, Tracked((log, pending)));
        let taker = AtomicBool::new(Ghost(instance), false, Tracked(Some(taken)));
        Latch { word, taker, instance }
    }

    /// Latches `s` after the signals that the latch holds, and returns the receipt that gives its
    /// place among every signal that the latch got.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn signal(&self, s: ApSignal) -> (receipt: Tracked<LatchProtocol::latched>)
        ensures
            receipt@.instance_id() == self.instance_id(),
            receipt@.value() == s,
    {
        proof {
            use_type_invariant(self);
        }
        let mut current = atomic_with_ghost!(&self.word => load(); ghost g => {});
        loop
            invariant
                self.wf(),
        {
            let next = Pending::from_word(current).then(s).word();
            let tracked mut receipt: Option<LatchProtocol::latched> = None;
            let result =
                atomic_with_ghost!(
                &self.word => compare_exchange(current, next);
                returning result;
                ghost g => {
                    if result is Ok {
                        proofs::lemma_word(summary(g.1.value()));
                        proofs::lemma_summary_push(g.1.value(), s);
                        receipt = Some(self.instance.borrow().latch(s, &mut g.0, &mut g.1));
                    }
                }
            );
            match result {
                Ok(_) => return Tracked(receipt.tracked_unwrap()),
                Err(actual) => current = actual,
            }
        }
    }

    /// Hands out the right to take the latch's signals, which the latch's CPU takes once: `None`
    /// if it's out already.
    pub fn taker(&self) -> (taker: Option<Taker<'_>>)
        ensures
            taker matches Some(taker) ==> taker.latch() == *self,
    {
        proof {
            use_type_invariant(self);
        }
        let tracked mut token: Option<LatchProtocol::taken> = None;
        let out =
            atomic_with_ghost!(
            &self.taker => swap(true);
            returning out;
            ghost g => {
                token = g;
                g = None;
            }
        );
        if out {
            None
        } else {
            Some(Taker { latch: self, token: Tracked(token.tracked_unwrap()) })
        }
    }

    /// Whether the latch holds no signals now.
    pub fn is_empty(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.word => load(); ghost g => {}) == 0
    }
}

impl Default for Latch {
    fn default() -> Latch {
        Latch::new()
    }
}

impl<'a> Taker<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.latch.wf()
        &&& self.token@.instance_id() == self.latch.instance@.id()
    }

    /// Takes the signals that the latch holds, and leaves it holding none: the summary of exactly
    /// the signals that it got since the previous take, in order.
    pub fn take(&mut self) -> (p: Pending)
        ensures
            final(self).latch() == old(self).latch(),
            old(self).taken().is_prefix_of(final(self).taken()),
            p == summary(final(self).taken().skip(old(self).taken().len() as int)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let latch = self.latch;
        let ghost before = self.token@.value();
        let ghost mut pending = Seq::empty();
        let word =
            atomic_with_ghost!(
            &latch.word => swap(0);
            ghost g => {
                pending = g.1.value();
                proofs::lemma_word(summary(pending));
                proofs::lemma_none_word();
                latch.instance.borrow().take(&mut g.1, self.token.borrow_mut());
            }
        );
        proof {
            assert(self.token@.value().skip(before.len() as int) =~= pending);
            assert(before =~= self.token@.value().subrange(0, before.len() as int));
        }
        Pending::from_word(word)
    }
}

/// How a parked CPU waits for signals: by spinning on its latch, or by halting until hv's NMI
/// kick wakes it.
pub trait Wait {
    /// Returns once `latch` may hold signals, or earlier.
    fn wait(&self, latch: &Latch);
}

/// Parks this CPU while its root vCPU waits for a SIPI: it applies the signals that `taker`
/// takes from its latch to the root vCPU's control block `block` and to `local`, the rest of the
/// vCPU's state, and waits for more, until the vCPU can run (`Next::Enter`) or INIT reaches the
/// BSP's vCPU (`Next::Reset`). A CPU also calls it when its root vCPU starts out waiting for a
/// SIPI, as root APs do. A vCPU that it lets run is in the state that the signals it took leave
/// it in, one after another, with no instruction in between.
#[verifier::exec_allows_no_decreases_clause]
pub fn park<B: ControlBlock, L: Local, W: Wait>(
    taker: &mut Taker,
    block: &mut B,
    local: &mut L,
    bsp: bool,
    signature: u32,
    cs: u64,
    wait: &W,
) -> (next: Next)
    requires
        cs == SEGMENT_ATTRIBUTES || cs == CODE_ATTRIBUTES,
    ensures
        next is Enter ==> !(final(block).guest().activity is WaitForSipi),
        next is Enter ==> final(block).guest() == run(
            old(block).guest(),
            final(taker).taken().skip(old(taker).taken().len() as int),
            signature,
            Init { cr4: B::spec_fixed().cr4, cs },
        ),
        next is Reset ==> bsp,
        !(next is Park),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        final(taker).latch() == old(taker).latch(),
        old(taker).taken().is_prefix_of(final(taker).taken()),
{
    let ghost placement = block.placement();
    let ghost start = taker.taken();
    proof {
        assert(start.skip(start.len() as int) =~= Seq::empty());
        assert(start =~= start.subrange(0, start.len() as int));
    }
    loop
        invariant
            block.placement() == placement,
            placement == old(block).placement(),
            old(block).canonical() ==> block.canonical(),
            start == old(taker).taken(),
            taker.latch() == old(taker).latch(),
            start.is_prefix_of(taker.taken()),
            cs == SEGMENT_ATTRIBUTES || cs == CODE_ATTRIBUTES,
            block.guest() == run(
                old(block).guest(),
                taker.taken().skip(start.len() as int),
                signature,
                Init { cr4: B::spec_fixed().cr4, cs },
            ),
    {
        let ghost before = taker.taken();
        let ghost g = block.guest();
        let p = taker.take();
        proof {
            let got = taker.taken().skip(before.len() as int);
            proofs::lemma_taken_since(start, before, taker.taken());
            let i = Init { cr4: B::spec_fixed().cr4, cs };
            super::proofs::lemma_summary(g, got, signature, i);
            proofs::lemma_run_append(
                old(block).guest(),
                before.skip(start.len() as int),
                got,
                signature,
                i,
            );
        }
        let next = apply(block, local, bsp, p, signature, cs);
        match next {
            Next::Park => wait.wait(taker.latch),
            _ => return next,
        }
    }
}

} // verus!
