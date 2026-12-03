// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The HPET table layout (IA-PC HPET Specification 1.0a Table 3).
use super::Hpet;
use crate::bytes::spec::*;
use crate::gas::spec::spec_gas;
use crate::sdt::spec::spec_header;
use vstd::prelude::*;

verus! {

pub open spec fn spec_hpet(t: Seq<u8>) -> Hpet {
    Hpet {
        header: spec_header(t),
        event_timer_block_id: spec_u32(t, 36),
        base_address: spec_gas(t, 40),
        hpet_number: t[52],
        min_clock_tick: spec_u16(t, 53),
        page_protection: t[55],
    }
}

} // verus!
