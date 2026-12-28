// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DR0 to DR3 around a block's run (`Block::run`). VMRUN and #VMEXIT move only DR6 and DR7 of the
//! debug registers (`hv_hwspec::svm::regs`, #1431), so hv switches these four itself: it loads the
//! block's before each run and takes back what the guest left after it. So every guest, the root or a
//! child, finds its own and never another guest's breakpoint addresses, and INIT's reset of them
//! reaches the processor.
//!
//! hv itself never uses them, and runs with DR7 as #VMEXIT leaves it, with every breakpoint disabled.
//! A guest's DR7.GD survives the #VMEXIT, so the first MOV of a debug register after it raises a
//! general-detect #DB before it runs, which hv's exception handler resumes.

use hv_intrinsics::{dr, hardware};
use vstd::prelude::*;

verus! {

/// DR0 to DR3 of the processor that runs this code, through hv-intrinsics. Trusted
/// (docs/TRUSTED.md): its ghost state says what the processor holds there.
pub struct DebugRegs {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    held: Ghost<[u64; 4]>,
}

impl DebugRegs {
    /// What the processor holds in DR0 to DR3, by number.
    pub closed spec fn held(&self) -> Seq<u64> {
        self.held@@
    }

    /// This processor's registers, whatever they hold.
    ///
    /// # Safety
    ///
    /// From here to the last use of this, the code stays on this processor, and nothing else writes
    /// DR0 to DR3 there but the guest that a run with this enters (`Block::run`).
    pub(super) unsafe fn new() -> Self
        no_unwind
    {
        DebugRegs { held: Ghost(arbitrary()) }
    }

    /// There are four of them.
    proof fn lemma_four(&self)
        ensures
            self.held().len() == 4,
    {
    }

    /// MOV from DR`n`.
    #[verifier::external_body]
    fn read(&self, n: u8) -> (v: u64)
        requires
            n < 4,
        ensures
            v == self.held()[n as int],
        no_unwind
    {
        dr::read_dr(n)
    }

    /// MOV of `v` to DR`n`.
    #[verifier::external_body]
    fn write(&mut self, n: u8, v: u64)
        requires
            n < 4,
        ensures
            final(self).held() == old(self).held().update(n as int, v),
        no_unwind
    {
        hardware::write_dr(n, v)
    }

    /// Loads `want` into DR0 to DR3, each only where the processor holds another value, since a MOV
    /// to a debug register serializes.
    pub(super) fn load(&mut self, want: &[u64; 4])
        ensures
            final(self).held() == want@,
        no_unwind
    {
        proof {
            self.lemma_four();
        }
        let mut n = 0u8;
        while n < 4
            invariant
                n <= 4,
                self.held().len() == 4,
                forall|i: int| 0 <= i < n ==> #[trigger] self.held()[i] == want@[i],
            decreases 4 - n,
        {
            let value = want[n as usize];
            if self.read(n) != value {
                self.write(n, value);
            }
            n += 1;
        }
        proof {
            assert(self.held() =~= want@);
        }
    }

    /// What the processor holds in DR0 to DR3.
    pub(super) fn save(&self) -> (d: [u64; 4])
        ensures
            d@ == self.held(),
        no_unwind
    {
        let d = [self.read(0), self.read(1), self.read(2), self.read(3)];
        proof {
            self.lemma_four();
            assert(d@ =~= self.held());
        }
        d
    }
}

} // verus!
