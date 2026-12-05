// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the NPT format, and the memory types of its leaves in hv-hwspec's model of nested
//! paging (`svm::memtype`).

use vstd::prelude::*;

use hv_hwspec::svm::memtype::{NestedMemType, nested_memory_type, pat_index_type};

use super::spec::*;
use super::*;
use crate::format::{fits, page_size};
use crate::hv::PAT;

verus! {

/// The host type that an NPT leaf made for `m` selects, the type of its entry of hv's PAT, which
/// every CPU runs with (§15.25.9), is `m`: a nested translation's host type is the one that hv's
/// NPT asked for.
pub proof fn lemma_host_type(m: MemType)
    ensures
        pat_of(m) < 8,
        pat_index_type(PAT, pat_of(m) as u64) == Some(nested_type(m)),
{
    assert(pat_index_type(PAT, 0) == Some(NestedMemType::Wb)) by (compute);
    assert(pat_index_type(PAT, 1) == Some(NestedMemType::Wt)) by (compute);
    assert(pat_index_type(PAT, 3) == Some(NestedMemType::Uc)) by (compute);
    assert(pat_index_type(PAT, 4) == Some(NestedMemType::Wc)) by (compute);
    assert(pat_index_type(PAT, 5) == Some(NestedMemType::Wp)) by (compute);
}

/// A guest access through a WB mapping of the guest's, under an NPT leaf whose type is `m`, the
/// MTRRs' type of the address, gets `m`, as it would without nested paging: the root's leaves
/// take the MTRRs' types, which start out as the physical MTRRs'. Through the guest's other types
/// the result is bare metal's too, but for WC over WP, WT, or WB memory, which gives WC+, write
/// combining that also probes the caches, where bare metal gives WC; both are uncacheable. Like
/// hv-hwspec's model, this covers accesses with the guest's paging on and caching enabled.
pub proof fn lemma_mtrr_typed(m: MemType)
    ensures
        nested_memory_type(NestedMemType::Wb, nested_type(m), nested_type(m)) == nested_type(m),
{
    match m {
        MemType::Uncacheable => {},
        MemType::WriteCombining => {},
        MemType::WriteThrough => {},
        MemType::WriteProtected => {},
        MemType::WriteBack => {},
    }
}

/// The entry of hv's PAT that `pat_of` picks for `m` is one of its eight, and holds `m`.
pub(super) proof fn lemma_pat_of(m: MemType)
    ensures
        pat_of(m) < 8,
        MemType::of_code(pat_code(pat_of(m))) == Some(m),
{
    let p = PAT;
    assert({
        &&& (p >> 0u64) & 0xff == 6
        &&& (p >> 8u64) & 0xff == 4
        &&& (p >> 24u64) & 0xff == 0
        &&& (p >> 32u64) & 0xff == 1
        &&& (p >> 40u64) & 0xff == 5
    }) by (bit_vector)
        requires
            p == 0x0007_0501_0007_0406u64,
    ;
}

/// Decoding hv's encoding of an entry gives the entry back.
pub(super) proof fn lemma_encoding(e: Entry<Attrs>, level: nat)
    requires
        fits(e, level),
        e matches Entry::Page { attrs, .. } ==> attrs.pat < 8,
    ensures
        interp(encoding(e, level), level) == e,
{
    match e {
        Entry::Absent => {
            assert(0u64 & 1 == 0) by (bit_vector);
        },
        Entry::Table { addr } => {
            let x = encoding(e, level);
            assert(x & 1 != 0 && x & 0x80 == 0 && x & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                requires
                    x == addr | 0x67,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            let pat = attrs.pat as u64;
            let w: u64 = if attrs.writable {
                0x2
            } else {
                0
            };
            let m: u64 = if attrs.mark {
                0x800
            } else {
                0
            };
            let n: u64 = if attrs.no_execute {
                0x8000_0000_0000_0000
            } else {
                0
            };
            let x = encoding(e, level);
            assert(page_size(level) == 0x1000 || page_size(level) == 0x20_0000 || page_size(level)
                == 0x4000_0000);
            if level == 1 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x000f_ffff_ffff_f000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 7) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | ((pat & 4) << 5) | m | n),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else if level == 2 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_ffe0_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10)) | m
                            | n),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_c000_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x800 != 0) == (m == 0x800)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x65 | w | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10)) | m
                            | n),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        m == 0x800 || m == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            }
        },
    }
}

} // verus!
