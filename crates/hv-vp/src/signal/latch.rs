// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A CPU's latch of the INIT and SIPI signals for its root vCPU. Any CPU latches a signal, and
//! the CPU itself takes the signals at its next safe point. One atomic word holds a `Pending`:
//! bit 9 for an INIT, bit 8 for a SIPI, and the SIPI's vector in bits 7:0. Latching is a
//! compare-and-swap loop, so the signals that reach a CPU are summarized in the order in which
//! the swaps succeed.

use vstd::atomic_ghost::AtomicU32;
use vstd::atomic_with_ghost;
use vstd::prelude::*;

use hv_virt::signal::ApSignal;

use super::Pending;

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
}

impl Default for Latch {
    fn default() -> Latch {
        Latch::new()
    }
}

} // verus!
