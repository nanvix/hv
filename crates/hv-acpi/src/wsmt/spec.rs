// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The WSMT's layout (Microsoft's specification of the WSMT, version 1.0, Table 1), and what the
//! firmware promises with every one that it lists.
use super::{NEEDED, SIGNATURE, Wsmt};
use crate::bytes::spec::*;
use crate::root_view::AcpiMemory;
use crate::root_view::spec::{listed, primary, root_table, table};
use crate::rsdp::Rsdp;
use crate::sdt::HEADER_LEN;
use vstd::prelude::*;

verus! {

pub open spec fn spec_wsmt(t: Seq<u8>) -> Wsmt {
    Wsmt { flags: spec_u32(t, 36) }
}

/// What the table at `address` promises, if it's a WSMT.
pub open spec fn promise<M: AcpiMemory>(mem: &M, address: u64) -> Option<Wsmt> {
    match table(mem, address) {
        Some(t) if t.subrange(0, 4) == SIGNATURE@ => Some(spec_wsmt(t)),
        _ => None,
    }
}

/// What `a` and `b` promise together: the flags that both have, or the one's if there's no other.
pub open spec fn both(a: Option<Wsmt>, b: Option<Wsmt>) -> Option<Wsmt> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Wsmt { flags: a.flags & b.flags }),
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

/// What the WSMTs among the tables at `addresses` promise together, or `None` if none is one.
pub open spec fn together<M: AcpiMemory>(mem: &M, addresses: Seq<u64>) -> Option<Wsmt>
    decreases addresses.len(),
{
    if addresses.len() == 0 {
        None
    } else {
        both(promise(mem, addresses[0]), together(mem, addresses.drop_first()))
    }
}

/// What the WSMTs that the RSDP's primary root table lists promise together.
pub open spec fn promises<M: AcpiMemory>(mem: &M, rsdp: Rsdp) -> Option<Wsmt> {
    match primary(rsdp) {
        Some((root, wide)) => match root_table(mem, root, wide) {
            Some(t) => together(mem, listed(t, HEADER_LEN as int, wide)),
            None => None,
        },
        None => None,
    }
}

/// The firmware vouches for its SMI handlers: the RSDP's primary root table lists a WSMT, and each
/// one that it lists has every flag that hv needs.
pub open spec fn vouched<M: AcpiMemory>(mem: &M, rsdp: Rsdp) -> bool {
    primary(rsdp) matches Some((root, wide)) && root_table(mem, root, wide) matches Some(t) && {
        let addresses = listed(t, HEADER_LEN as int, wide);
        &&& exists|i: int| 0 <= i < addresses.len() && #[trigger] promise(mem, addresses[i]) is Some
        &&& forall|i: int|
            0 <= i < addresses.len() ==> (#[trigger] promise(mem, addresses[i]) matches Some(one)
                ==> one.flags & NEEDED == NEEDED)
    }
}

} // verus!
