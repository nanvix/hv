// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the EPT format.

use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::format::{fits, page_size};

verus! {

/// Decoding hv's encoding of an entry gives the entry back.
pub(super) proof fn lemma_encoding(e: Entry<Attrs>, level: nat)
    requires
        fits(e, level),
        e matches Entry::Page { attrs, .. } ==> attrs_ok(attrs),
    ensures
        interp(encoding(e, level), level) == e,
{
    match e {
        Entry::Absent => {
            assert(0u64 & 7 == 0) by (bit_vector);
        },
        Entry::Table { addr } => {
            let x = encoding(e, level);
            assert(x & 7 != 0 && x & 0x80 == 0 && x & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                requires
                    x == addr | 0x7,
                    addr % 0x1000 == 0,
                    addr < 0x10_0000_0000_0000,
            ;
        },
        Entry::Page { addr, attrs } => {
            let t = attrs.memtype as u64;
            let w: u64 = if attrs.write {
                0x2
            } else {
                0
            };
            let x: u64 = if attrs.execute {
                0x4
            } else {
                0
            };
            let i: u64 = if attrs.ipat {
                0x40
            } else {
                0
            };
            let s: u64 = if level == 1 {
                0
            } else {
                0x80
            };
            let entry = encoding(e, level);
            assert(page_size(level) == 0x1000 || page_size(level) == 0x20_0000 || page_size(level)
                == 0x4000_0000);
            assert({
                &&& entry & 7 != 0
                &&& entry & 0x1 != 0
                &&& (entry & 0x2 != 0) == (w == 0x2)
                &&& (entry & 0x4 != 0) == (x == 0x4)
                &&& (entry >> 3) & 7 == t
                &&& (entry & 0x40 != 0) == (i == 0x40)
                &&& (entry & 0x80 != 0) == (s == 0x80)
            }) by (bit_vector)
                requires
                    entry == addr | (0x1 | w | x | (t << 3) | i | s),
                    addr % 0x1000 == 0,
                    t < 8,
                    w == 0x2 || w == 0,
                    x == 0x4 || x == 0,
                    i == 0x40 || i == 0,
                    s == 0x80 || s == 0,
            ;
            if level == 1 {
                assert(entry & 0x000f_ffff_ffff_f000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s),
                        addr % 0x1000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                ;
            } else if level == 2 {
                assert(entry & 0x000f_ffff_ffe0_0000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s),
                        addr % 0x20_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                ;
            } else {
                assert(entry & 0x000f_ffff_c000_0000 == addr) by (bit_vector)
                    requires
                        entry == addr | (0x1 | w | x | (t << 3) | i | s),
                        addr % 0x4000_0000 == 0,
                        addr < 0x10_0000_0000_0000,
                        t < 8,
                        w == 0x2 || w == 0,
                        x == 0x4 || x == 0,
                        i == 0x40 || i == 0,
                        s == 0x80 || s == 0,
                ;
            }
        },
    }
}

} // verus!
