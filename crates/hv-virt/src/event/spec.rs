// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The event that hv injects, if the guest can take it: the delivery that the last exit
/// interrupted, or else a pending NMI that the guest can take, or else the pending interrupt.
pub open spec fn chosen(
    interrupted: Option<Injection>,
    nmi: bool,
    interrupt: Option<u8>,
    s: Interruptibility,
) -> Option<Injection> {
    let candidate = match interrupted {
        Some(e) => Some(e),
        None => if nmi && s.can_take(Injection::Nmi) {
            Some(Injection::Nmi)
        } else if let Some(vector) = interrupt {
            Some(Injection::Interrupt { vector })
        } else {
            None
        },
    };
    if candidate matches Some(e) && s.can_take(e) {
        candidate
    } else {
        None
    }
}

} // verus!
