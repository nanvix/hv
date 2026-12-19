// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The sleep types of the soft-off state, \_S5_, from the DSDT's AML (ACPI 6.5 §7.4.2.6): the
//! values that the OS writes to the SLP_TYP fields of PM1a_CNT and PM1b_CNT, with SLP_EN, to
//! power the platform off. hv lets the root write SLP_EN with those values only, so that the
//! root can power off but not suspend under hv.
//!
//! Without an AML interpreter, `s5` looks for the NameSeg `_S5_` in the AML and decodes the one
//! form that firmware uses, `Name (_S5_, Package (n) { a, b, ... })` with constant `a` and `b`.
//! Anything else is `Unusable`, and so is a second `_S5_`, which could be another definition or a
//! reference: the caller then refuses every sleep request, rather than risk a suspend.
//!
//! The scan trusts the firmware's AML to be sane, as hv trusts the firmware: it doesn't track
//! scopes, so it takes a lone `_S5_` defined anywhere, such as in `Scope (\_SB)`, for \_S5_; and it
//! takes an 08H right before the NameSeg for NameOp, though a PkgLength of 8 before a NameString
//! (`Method`, `Scope`, or `Device`) would match too.
//!
//! `controls` finds the registers that take those values, and the other ways to request a sleep
//! state, in the FADT.
pub mod controls;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::prelude::*;

verus! {

/// What the AML says about \_S5_.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum S5 {
    /// `_S5_` doesn't occur.
    Absent,
    /// \_S5_ is a package whose first two elements are the sleep types for PM1a_CNT (`a`) and
    /// PM1b_CNT (`b`).
    Types { a: u8, b: u8 },
    /// `_S5_` occurs more than once, or its one occurrence isn't a name for a package with two
    /// constant sleep types.
    Unusable,
}

/// Finds \_S5_'s sleep types in `aml`, the definition block of a DSDT (after its 36-byte
/// header), which the caller has validated.
pub fn s5(aml: &[u8]) -> (r: S5)
    ensures
        r == spec::s5(aml@),
{
    let mut i: usize = 0;
    // How many times `_S5_` occurs below `i`, up to 2, and where it first does (`i` while it
    // doesn't).
    let mut n: usize = 0;
    let mut p: usize = 0;
    while i < aml.len()
        invariant
            i <= aml.len(),
            n == (if spec::count(aml@, i as int) >= 2 {
                2
            } else {
                spec::count(aml@, i as int)
            }),
            p == spec::first(aml@, i as int),
            (n == 0) == (p == i),
            p <= i,
            n > 0 ==> spec::name_at(aml@, p as int),
        decreases aml.len() - i,
    {
        if name_at(aml, i) {
            if n == 0 {
                p = i;
            }
            if n < 2 {
                n += 1;
            }
        } else if n == 0 {
            p = i + 1;
        }
        i += 1;
    }
    if n == 0 {
        S5::Absent
    } else if n == 1 {
        decode(aml, p)
    } else {
        S5::Unusable
    }
}

fn name_at(aml: &[u8], i: usize) -> (r: bool)
    requires
        i < aml.len(),
    ensures
        r == spec::name_at(aml@, i as int),
{
    aml.len() - i >= 4 && aml[i] == 0x5f && aml[i + 1] == 0x53 && aml[i + 2] == 0x35 && aml[i + 3]
        == 0x5f
}

/// Decodes `Name (_S5_, Package (n) { a, b, ... })`, whose NameSeg is at `p`.
fn decode(aml: &[u8], p: usize) -> (r: S5)
    requires
        spec::name_at(aml@, p as int),
    ensures
        r == spec::decode(aml@, p as int),
{
    let named = (p >= 1 && aml[p - 1] == 0x08) || (p >= 2 && aml[p - 1] == 0x5c && aml[p - 2]
        == 0x08);
    let op = p + 4;
    if !named || aml.len() - op < 2 || aml[op] != 0x12 {
        return S5::Unusable;
    }
    let at = op + 1;
    let follow = (aml[at] / 64) as usize;
    if aml.len() - at <= follow + 1 {
        return S5::Unusable;
    }
    let elements = at + 1 + follow;
    let len = pkg_len(aml, at, follow) as usize;
    if len > aml.len() - at {
        return S5::Unusable;
    }
    let end = at + len;
    if elements >= end || aml[elements] < 2 {
        return S5::Unusable;
    }
    match element(aml, elements + 1, end) {
        Some((a, size)) => match element(aml, elements + 1 + size, end) {
            Some((b, _)) => if a <= 7 && b <= 7 {
                S5::Types { a, b }
            } else {
                S5::Unusable
            },
            None => S5::Unusable,
        },
        None => S5::Unusable,
    }
}

/// The PkgLength at `at`, whose lead byte says that `follow` bytes follow it.
fn pkg_len(aml: &[u8], at: usize, follow: usize) -> (r: u32)
    requires
        at + follow < aml.len(),
        follow == aml@[at as int] / 64,
    ensures
        r as int == spec::pkg_len(aml@, at as int),
{
    let lead = aml[at] as u32;
    if follow == 0 {
        lead % 64
    } else {
        let low = lead % 16 + aml[at + 1] as u32 * 16;
        let mid = if follow >= 2 {
            aml[at + 2] as u32 * 0x1000
        } else {
            0
        };
        let high = if follow >= 3 {
            aml[at + 3] as u32 * 0x10_0000
        } else {
            0
        };
        low + mid + high
    }
}

/// The constant package element at `at`, as its value and size, if it's one that `s5` takes
/// and it ends by `end`.
fn element(aml: &[u8], at: usize, end: usize) -> (r: Option<(u8, usize)>)
    requires
        at <= end <= aml.len(),
    ensures
        match r {
            Some((v, size)) => spec::element(aml@, at as int, end as int) == Some(
                (v as int, size as int),
            ) && at + size <= end,
            None => spec::element(aml@, at as int, end as int) is None,
        },
{
    if at < end && aml[at] == 0x00 {
        Some((0, 1))
    } else if at < end && aml[at] == 0x01 {
        Some((1, 1))
    } else if end - at >= 2 && aml[at] == 0x0a {
        Some((aml[at + 1], 2))
    } else {
        None
    }
}

} // verus!
