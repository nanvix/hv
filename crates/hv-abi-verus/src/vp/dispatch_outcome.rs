// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`DispatchOutcome`]'s associated constants.
use vstd::prelude::*;

use super::DispatchOutcome;

verus! {

pub const INTERRUPTED: DispatchOutcome = DispatchOutcome(0);

pub const EXIT: DispatchOutcome = DispatchOutcome(1);

pub const HALTED: DispatchOutcome = DispatchOutcome(2);

} // verus!

const _: () = {
    assert!(INTERRUPTED.0 == DispatchOutcome::INTERRUPTED.0);
    assert!(EXIT.0 == DispatchOutcome::EXIT.0);
    assert!(HALTED.0 == DispatchOutcome::HALTED.0);
};
