// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A CPU's latch of the INIT and SIPI signals for its root vCPU, and the loop in which a CPU parks
//! while its root vCPU waits for a SIPI. Any CPU latches a signal, and the CPU itself takes the
//! signals at its next safe point. One atomic word holds a `Pending`: bit 9 for an INIT, bit 8
//! for a SIPI, and the SIPI's vector in bits 7:0. Latching is a compare-and-swap loop, so the
//! signals that reach a CPU are summarized in the order in which the swaps succeed.

use vstd::atomic_ghost::AtomicU32;
use vstd::atomic_with_ghost;
use vstd::prelude::*;

use hv_virt::block::ControlBlock;
use hv_virt::signal::ApSignal;

use super::{Local, Next, Pending, apply};

#[cfg(test)]
mod tests;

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

struct_with_invariants! {
    /// A CPU's latch of the INIT and SIPI signals for its root vCPU.
    pub struct Latch {
        word: AtomicU32<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        invariant on word is (v: u32, g: ()) {
            true
        }
    }
}

impl Latch {
    /// A latch that holds no signals.
    pub const fn new() -> Latch {
        Latch { word: AtomicU32::new(Ghost(()), 0, Tracked(())) }
    }

    /// Latches `s` after the signals that the latch holds.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn signal(&self, s: ApSignal) {
        proof {
            use_type_invariant(self);
        }
        let mut current = atomic_with_ghost!(&self.word => load(); ghost g => {});
        loop
            invariant
                self.wf(),
        {
            let next = Pending::from_word(current).then(s).word();
            let result =
                atomic_with_ghost!(&self.word => compare_exchange(current, next); ghost g => {});
            match result {
                Ok(_) => return,
                Err(actual) => current = actual,
            }
        }
    }

    /// Takes the signals that the latch holds, and leaves it holding none.
    pub fn take(&self) -> Pending {
        proof {
            use_type_invariant(self);
        }
        let word = atomic_with_ghost!(&self.word => swap(0); ghost g => {});
        Pending::from_word(word)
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

/// How a parked CPU waits for signals: by spinning on its latch, or by halting until hv's NMI
/// kick wakes it.
pub trait Wait {
    /// Returns once `latch` may hold signals, or earlier.
    fn wait(&self, latch: &Latch);
}

/// Parks this CPU while its root vCPU waits for a SIPI: it applies the signals that its latch
/// gets to the root vCPU's control block `block` and to `local`, the rest of the vCPU's state,
/// and waits for more, until the vCPU can run (`Next::Enter`) or INIT reaches the BSP's vCPU
/// (`Next::Reset`). A CPU also calls it when its root vCPU starts out waiting for a SIPI, as root
/// APs do.
#[verifier::exec_allows_no_decreases_clause]
pub fn park<B: ControlBlock, L: Local, W: Wait>(
    latch: &Latch,
    block: &mut B,
    local: &mut L,
    bsp: bool,
    signature: u32,
    wait: &W,
) -> (next: Next)
    ensures
        next is Enter ==> !(final(block).guest().activity is WaitForSipi),
        next is Reset ==> bsp,
        !(next is Park),
        final(block).placement() == old(block).placement(),
{
    let ghost placement = block.placement();
    loop
        invariant
            block.placement() == placement,
            placement == old(block).placement(),
    {
        let next = apply(block, local, bsp, latch.take(), signature);
        match next {
            Next::Park => wait.wait(latch),
            _ => return next,
        }
    }
}

} // verus!
