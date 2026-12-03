// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries hv builds, and the tables that hold them.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::vtd::ContextEntry;
use vstd::prelude::*;

use super::*;

verus! {

pub open spec fn spec_root_entry(ctp: u64) -> Entry128 {
    Entry128 { lo: ctp | 1, hi: 0 }
}

pub open spec fn spec_context_entry(slptp: u64, did: u64) -> Entry128 {
    Entry128 { lo: slptp | 1, hi: (did << 8u64) | AW_4_LEVEL }
}

/// The hardware model's view of a context entry.
pub open spec fn as_context(e: Entry128) -> ContextEntry {
    ContextEntry { lo: e.lo, hi: e.hi }
}

/// `mem` holds 256 copies of `e` in the table at `table`, which has 16-byte entries.
pub open spec fn copies(mem: PhysMem, table: u64, e: Entry128) -> bool {
    forall|i: u64|
        #![trigger mem((table + 16 * i) as u64)]
        i < 256 ==> mem((table + 16 * i) as u64) == e.lo && mem((table + 16 * i + 8) as u64) == e.hi
}

} // verus!
