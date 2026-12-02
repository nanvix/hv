// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The AML that `s5` reads (ACPI 6.5 §20.2): `DefName := NameOp NameString DataRefObject`, with
//! NameOp 08H and an optional root prefix `\` (5CH) before the NameSeg; `DefPackage := PackageOp
//! PkgLength NumElements PackageElementList`, with PackageOp 12H; and the constant elements
//! ZeroOp (00H), OneOp (01H), and `BytePrefix ByteData` (0AH).

use vstd::prelude::*;

use super::*;

verus! {

/// Whether `aml` holds the NameSeg `_S5_` at offset `i`.
pub open spec fn name_at(aml: Seq<u8>, i: int) -> bool {
    0 <= i && i + 4 <= aml.len() && aml[i] == 0x5f && aml[i + 1] == 0x53 && aml[i + 2] == 0x35
        && aml[i + 3] == 0x5f
}

/// How many times `_S5_` occurs in `aml` at offsets below `n`.
pub open spec fn count(aml: Seq<u8>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        count(aml, n - 1) + if name_at(aml, n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// The first offset below `n` where `_S5_` occurs, or `n` if it doesn't.
pub open spec fn first(aml: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else if first(aml, n - 1) < n - 1 {
        first(aml, n - 1)
    } else if name_at(aml, n - 1) {
        n - 1
    } else {
        n
    }
}

/// Whether the NameSeg at offset `p` is a DefName's NameString: NameOp right before it, or
/// NameOp and the root prefix.
pub open spec fn named(aml: Seq<u8>, p: int) -> bool {
    ||| p >= 1 && aml[p - 1] == 0x08
    ||| p >= 2 && aml[p - 1] == 0x5c && aml[p - 2] == 0x08
}

/// The PkgLength that starts at offset `at`: its lead byte's bits 7:6 count the bytes that follow
/// it, and the length is the lead byte's bits 5:0 if none do, and otherwise its bits 3:0 below the
/// following bytes, least significant first. The length counts from `at` to the package's end.
pub open spec fn pkg_len(aml: Seq<u8>, at: int) -> int {
    let lead = aml[at] as int;
    let follow = lead / 64;
    if follow == 0 {
        lead % 64
    } else {
        lead % 16 + aml[at + 1] as int * 16 + (if follow >= 2 {
            aml[at + 2] as int * 0x1000
        } else {
            0
        }) + (if follow >= 3 {
            aml[at + 3] as int * 0x10_0000
        } else {
            0
        })
    }
}

/// The constant package element at offset `at`, as its value and size, if it's one that `s5`
/// takes and it ends by `end`.
pub open spec fn element(aml: Seq<u8>, at: int, end: int) -> Option<(int, int)> {
    if at < end && aml[at] == 0x00 {
        Some((0, 1))
    } else if at < end && aml[at] == 0x01 {
        Some((1, 1))
    } else if at + 1 < end && aml[at] == 0x0a {
        Some((aml[at + 1] as int, 2))
    } else {
        None
    }
}

/// The sleep types of `Name (_S5_, Package (n) { a, b, ... })` with its NameSeg at offset `p`, in
/// `aml`: `a` and `b` must be constants that fit the 3-bit SLP_TYP fields, and the package at
/// least two elements that fit in it, and in `aml`.
pub open spec fn decode(aml: Seq<u8>, p: int) -> S5 {
    let op = p + 4;
    let at = op + 1;
    if !(named(aml, p) && at < aml.len() && aml[op] == 0x12) {
        S5::Unusable
    } else {
        let elements = at + 1 + aml[at] as int / 64;
        let end = at + pkg_len(aml, at);
        if !(elements < end && end <= aml.len() && aml[elements] >= 2) {
            S5::Unusable
        } else {
            match element(aml, elements + 1, end) {
                Some((a, size)) => match element(aml, elements + 1 + size, end) {
                    Some((b, _)) => if a <= 7 && b <= 7 {
                        S5::Types { a: a as u8, b: b as u8 }
                    } else {
                        S5::Unusable
                    },
                    None => S5::Unusable,
                },
                None => S5::Unusable,
            }
        }
    }
}

/// What `s5` finds in `aml`: nothing if `_S5_` doesn't occur, and the decoded name if it occurs
/// once.
pub open spec fn s5(aml: Seq<u8>) -> S5 {
    let n = count(aml, aml.len() as int);
    if n == 0 {
        S5::Absent
    } else if n == 1 {
        decode(aml, first(aml, aml.len() as int))
    } else {
        S5::Unusable
    }
}

} // verus!
