// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory calls (class 1), all rep calls: their headers, which give every rep its inputs.

use vstd::prelude::*;

use hv_abi_verus::memory::{Access, LARGE_PAGE_PAGES, access, call_code, gpa_pages_header};
#[cfg(verus_only)]
use hv_spec::abi::decode::{
    Inputs,
    memory::{decode, form},
};
#[cfg(verus_only)]
use hv_spec::hypercall::Hypercall;

use crate::control;
use crate::page::{self, Page};
use crate::rep::Reps;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The guest pages of 64-bit addresses, which bound a call's guest pages.
const GFN_RANGE: u64 = 0x10_0000_0000_0000;

/// The reps of the memory call of control word `rcx`, with `count` reps, from the header of input
/// page `input`; `None` if the header is invalid.
pub fn reps(rcx: u64, count: u16, input: &Page) -> (r: Option<Reps>)
    requires
        form(hv_spec::abi::code(rcx as nat)) matches Some(f)
            && f matches hv_spec::abi::decode::Form::Rep { max, .. } && count <= max,
        count == hv_spec::abi::rep_count(rcx as nat),
    ensures
        forall|i: Inputs|
            i.rcx == rcx && i.page == input@ ==> match #[trigger] decode(i) {
                Hypercall::Rep { reps, start } => r matches Some(x) && reps
                    == crate::rep::spec::reps(x, input@, count as nat) && start
                    == hv_spec::abi::rep_start(rcx as nat) && crate::rep::spec::fits(
                    x,
                    count as nat,
                ),
                _ => r is None,
            },
        r matches Some(x) ==> form(hv_spec::abi::code(rcx as nat)) matches Some(f)
            && f matches hv_spec::abi::decode::Form::Rep { output, .. } && x.spec_has_output()
            == output,
{
    let code = control::code(rcx);
    if code == call_code::DEPOSIT_MEMORY.0 || code == call_code::WITHDRAW_MEMORY.0 {
        if page::read_u64(input, 0) != 0 {
            None
        } else if code == call_code::DEPOSIT_MEMORY.0 {
            Some(Reps::Deposit)
        } else {
            Some(Reps::Withdraw)
        }
    } else {
        let (partition, first, flags) = (
            page::read_u64(input, 0),
            page::read_u64(input, 8),
            page::read_u64(input, 16),
        );
        let large = flags & gpa_pages_header::LARGE_PAGE != 0;
        let reserved = if code == call_code::MAP_GPA_PAGES.0 || code
            == call_code::PROTECT_GPA_PAGES.0 {
            access::RESERVED & !gpa_pages_header::LARGE_PAGE
        } else if code == call_code::UNMAP_GPA_PAGES.0 {
            !gpa_pages_header::LARGE_PAGE
        } else {
            !0u64
        };
        proof {
            proofs::lemma_span(input@, count as nat);
        }
        let span = if large {
            LARGE_PAGE_PAGES * count as u64
        } else {
            count as u64
        };
        let access = Access(flags & !gpa_pages_header::LARGE_PAGE);
        if flags & reserved != 0 || first > GFN_RANGE - span {
            None
        } else if code == call_code::MAP_GPA_PAGES.0 {
            proof {
                proofs::lemma_rights(flags);
            }
            Some(Reps::Map { partition, first, access, large })
        } else if code == call_code::UNMAP_GPA_PAGES.0 {
            Some(Reps::Unmap { partition, first, large })
        } else if code == call_code::PROTECT_GPA_PAGES.0 {
            proof {
                proofs::lemma_rights(flags);
            }
            Some(Reps::Protect { partition, first, access, large })
        } else {
            proof {
                proofs::lemma_query(code as nat, input@);
            }
            Some(Reps::Query { partition, first })
        }
    }
}

} // verus!
