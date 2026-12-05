// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about exit codes: each one that hv decodes is the position of its intercept's bit in
//! Table B-1, as Appendix C says of every intercept.

use vstd::prelude::*;

use super::*;
use crate::bits::*;

verus! {

/// The exit codes name the intercept bits that Table B-1 gives their intercepts: CR8's read and
/// write (vector 0, bits 8 and 24), INTR, IOIO_PROT, MSR_PROT, and shutdown (vector 3, bits 0,
/// 27, 28, and 31), VMRUN and RDPRU (vector 4, bits 0 and 14), INVLPGB (vector 5, bit 0), and each
/// exception vector's (vector 2).
pub proof fn lemma_codes_are_bits(c: Control)
    ensures
        intercepted(c, VMEXIT_CR8_READ) == bit(c.intercept_cr as u64, 8),
        intercepted(c, VMEXIT_CR8_WRITE) == bit(c.intercept_cr as u64, 24),
        intercepted(c, VMEXIT_INTR) == bit(c.intercept_misc1 as u64, 0),
        intercepted(c, VMEXIT_IOIO) == bit(c.intercept_misc1 as u64, 27),
        intercepted(c, VMEXIT_MSR) == bit(c.intercept_misc1 as u64, 28),
        intercepted(c, VMEXIT_SHUTDOWN) == bit(c.intercept_misc1 as u64, 31),
        intercepted(c, VMEXIT_VMRUN) == bit(c.intercept_misc2 as u64, 0),
        intercepted(c, VMEXIT_RDPRU) == bit(c.intercept_misc2 as u64, 14),
        intercepted(c, VMEXIT_INVLPGB) == bit(c.intercept_misc3 as u64, 0),
        forall|v: u64|
            v < 32 ==> #[trigger] intercepted(c, (VMEXIT_EXCP0 + v) as u64) == bit(
                c.intercept_exceptions as u64,
                v,
            ),
{
    assert forall|v: u64| v < 32 implies #[trigger] intercepted(c, (VMEXIT_EXCP0 + v) as u64)
        == bit(c.intercept_exceptions as u64, v) by {
        let code = (VMEXIT_EXCP0 + v) as u64;
        assert(code / 32 == 2 && code % 32 == v);
    }
}

} // verus!
