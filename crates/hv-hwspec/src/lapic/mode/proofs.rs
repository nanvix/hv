// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC's registers across power-up, INIT, and changes of mode.

use vstd::prelude::*;

use crate::lapic::access::Apic;

use super::*;

verus! {

/// The registers after power-up, and after an INIT, are well formed, and an INIT keeps the IDs
/// and the version.
pub proof fn lemma_init(a: Apic, id: u32, version: u32)
    ensures
        apic_wf(power_up(id, version)),
        apic_wf(init(a)),
        init(a).x2apic_id == a.x2apic_id,
        init(a).xapic_id == a.xapic_id,
        init(a).version == a.version,
{
}

/// A second INIT changes nothing.
pub proof fn lemma_init_twice(a: Apic)
    ensures
        init(init(a)) == init(a),
{
}

} // verus!
