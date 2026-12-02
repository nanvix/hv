// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the x86-64 format.

use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::format::{fits, page_size};

verus! {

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
                    x == addr | 0x27,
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
            let u: u64 = if attrs.user {
                0x4
            } else {
                0
            };
            let g: u64 = if attrs.global {
                0x100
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
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 7) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | ((pat & 4) << 5) | g | n),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else if level == 2 {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_ffe0_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10))
                            | g | n),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            } else {
                assert({
                    &&& x & 1 != 0
                    &&& x & 0x80 != 0
                    &&& x & 0x000f_ffff_c000_0000 == addr
                    &&& (x & 0x2 != 0) == (w == 0x2)
                    &&& (x & 0x4 != 0) == (u == 0x4)
                    &&& (x & 0x100 != 0) == (g == 0x100)
                    &&& (x >> 63 != 0) == (n != 0)
                    &&& ((x >> 3) & 3) | (((x >> 12) & 1) << 2) == pat
                }) by (bit_vector)
                    requires
                        x == addr | (0x61 | w | u | ((pat & 3) << 3) | (0x80 | ((pat & 4) << 10))
                            | g | n),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        pat < 8,
                        w == 0x2 || w == 0,
                        u == 0x4 || u == 0,
                        g == 0x100 || g == 0,
                        n == 0x8000_0000_0000_0000 || n == 0,
                ;
            }
        },
    }
}

} // verus!
