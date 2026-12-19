// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events that VMRUN injects into a guest through the VMCB's EVENTINJ field, and that #VMEXIT
//! reports in EXITINTINFO, which has the same format (APM Vol. 2 §15.7.2, §15.20, Figure 15-5):
//! the format, the exception vectors (§8.2, Table 8-1), and the injections that VMRUN accepts.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

verus! {

/// TYPE 0: an external or virtual interrupt (INTR) (Table 15-11).
pub open spec const EVENT_INTR: u64 = 0;

/// TYPE 2: an NMI.
pub open spec const EVENT_NMI: u64 = 2;

/// TYPE 3: an exception, a fault or a trap.
pub open spec const EVENT_EXCEPTION: u64 = 3;

/// TYPE 4: a software interrupt, as INTn raises.
pub open spec const EVENT_SOFTWARE_INT: u64 = 4;

/// VECTOR, bits 7:0: the IDT vector of the interrupt or exception, which an NMI ignores.
pub open spec fn event_vector(e: u64) -> u64 {
    bits(e, 7, 0)
}

/// TYPE, bits 10:8: the kind of event (Table 15-11). The values other than 0, 2, 3, and 4 are
/// reserved.
pub open spec fn event_type(e: u64) -> u64 {
    bits(e, 10, 8)
}

/// EV, bit 11: the exception pushes ERRORCODE onto the stack.
pub open spec fn event_ev(e: u64) -> bool {
    bit(e, 11)
}

/// V, bit 31: the field holds an event.
pub open spec fn event_valid(e: u64) -> bool {
    bit(e, 31)
}

/// ERRORCODE, bits 63:32: the error code that EV pushes.
pub open spec fn event_error_code(e: u64) -> u64 {
    bits(e, 63, 32)
}

/// Whether `vector` is that of an exception that a guest without SEV can take (Table 8-1): the
/// vectors from 0 to 21 but the NMI's (2) and the reserved 9, 15, and 20. Of the other vectors
/// below 32, 22 to 27 and 31 are reserved, #HV (28) and #VC (29) are SEV guests', and #SX (30)
/// is the host's.
pub open spec fn exception_vector(vector: u64) -> bool {
    vector <= 21 && vector != 2 && vector != 9 && vector != 15 && vector != 20
}

/// Whether exception `vector` pushes an error code in protected mode (§8.2): #DF (8), #TS (10),
/// #NP (11), #SS (12), #GP (13), #PF (14), #AC (17), and #CP (21).
pub open spec fn exception_error_code(vector: u64) -> bool {
    vector == 8 || 10 <= vector <= 14 || vector == 17 || vector == 21
}

/// Whether VMRUN delivers EVENTINJ `e` rather than exiting with VMEXIT_INVALID, for a guest that
/// is in protected mode if `protected`, and in 64-bit mode if `mode64` (§15.20). Unless V is
/// clear, TYPE isn't reserved, and an exception's vector is an exception's, which excludes the
/// NMI's. VMRUN also refuses an event that's impossible in the guest's mode, such as #BR in
/// 64-bit mode. The model reads that conservatively, as #BR and #OF in 64-bit mode, where their
/// instructions BOUND and INTO don't exist, and as an error code that doesn't match the event: an
/// exception pushes one exactly if it's one of those that push one and the guest is in protected
/// mode (real mode pushes none, §8.6), and no other event does. Bits 30:12, which should be zero,
/// are zero.
pub open spec fn injection_ok(e: u64, protected: bool, mode64: bool) -> bool {
    let kind = event_type(e);
    let vector = event_vector(e);
    event_valid(e) ==> {
        &&& kind == EVENT_INTR || kind == EVENT_NMI || kind == EVENT_EXCEPTION || kind
            == EVENT_SOFTWARE_INT
        &&& kind == EVENT_EXCEPTION ==> exception_vector(vector) && !(mode64 && (vector == 4
            || vector == 5))
        &&& event_ev(e) == (kind == EVENT_EXCEPTION && exception_error_code(vector) && protected)
        &&& bits(e, 30, 12) == 0
    }
}

} // verus!
