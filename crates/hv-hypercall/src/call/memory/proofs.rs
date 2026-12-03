// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the memory calls' headers.

use vstd::prelude::*;

use hv_abi_verus::memory::call_code::{MAP_GPA_PAGES, PROTECT_GPA_PAGES, UNMAP_GPA_PAGES};
use hv_abi_verus::memory::{Access, LARGE_PAGE_PAGES, access, gpa_pages_header};
use hv_spec::abi::decode::memory::{gpa_rep, large, perms, rep_pages};
use hv_spec::abi::decode::{le_u64, value};
use hv_spec::hypercall::Rep;

use crate::rep::spec::pages;

verus! {

/// A map's or a protect's rights, its flags without the large-page flag, grant what its flags
/// grant.
pub(super) proof fn lemma_rights(flags: u64)
    ensures
        crate::handler::spec::perms(Access(flags & !gpa_pages_header::LARGE_PAGE)) == perms(flags),
{
    assert(access::READ.0 == 1 && access::WRITE.0 == 2 && access::EXECUTE.0 == 4) by (compute_only);
    assert(gpa_pages_header::LARGE_PAGE == 0x8000_0000) by (compute_only);
    let a = flags & !0x8000_0000u64;
    assert(a & 1 == flags & 1 && a & 2 == flags & 2 && a & 4 == flags & 4) by (bit_vector)
        requires
            a == flags & !0x8000_0000u64,
    ;
}

/// The guest pages that `count` reps of the call with input page `p` cover: `count` large pages'
/// with the large-page flag, else `count`.
pub(super) proof fn lemma_span(p: Seq<u8>, count: nat)
    requires
        count <= 0xffff,
    ensures
        large(p) ==> count * rep_pages(p) == LARGE_PAGE_PAGES as nat * count,
        !large(p) ==> count * rep_pages(p) == count,
        LARGE_PAGE_PAGES as nat * count <= 0xffff * 512,
        count * pages(large(p)) == count * rep_pages(p),
{
    let n = rep_pages(p);
    assert(LARGE_PAGE_PAGES as nat * count <= 0xffff * 512) by (nonlinear_arith)
        requires
            LARGE_PAGE_PAGES == 512,
            count <= 0xffff,
    ;
    if large(p) {
        assert(count * n == LARGE_PAGE_PAGES as nat * count) by (nonlinear_arith)
            requires
                n == 512,
                LARGE_PAGE_PAGES == 512,
        ;
    } else {
        assert(count * n == count) by (nonlinear_arith)
            requires
                n == 1,
        ;
    }
}

/// A query takes no flags, so rep `r` of a call on guest pages that maps, unmaps, or protects
/// none is the query of guest page `first + r`.
pub(super) proof fn lemma_query(code: nat, p: Seq<u8>)
    requires
        le_u64(p, 16) & !0u64 == 0,
        code != value(MAP_GPA_PAGES),
        code != value(UNMAP_GPA_PAGES),
        code != value(PROTECT_GPA_PAGES),
    ensures
        forall|r: int| #[trigger]
            gpa_rep(code, p, r) == (Rep::QueryGpa {
                partition: le_u64(p, 0) as nat,
                gfn: (le_u64(p, 8) + r) as nat,
            }),
{
    let flags = le_u64(p, 16);
    assert(gpa_pages_header::LARGE_PAGE == 0x8000_0000) by (compute_only);
    assert(flags & 0x8000_0000 == 0) by (bit_vector)
        requires
            flags & !0u64 == 0,
    ;
    assert(!large(p));
    assert forall|r: int| #[trigger]
        gpa_rep(code, p, r) == (Rep::QueryGpa {
            partition: le_u64(p, 0) as nat,
            gfn: (le_u64(p, 8) + r) as nat,
        }) by {
        assert(r * rep_pages(p) == r) by (nonlinear_arith)
            requires
                rep_pages(p) == 1,
        ;
    }
}

} // verus!
