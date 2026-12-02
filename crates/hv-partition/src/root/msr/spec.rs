// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// What table `t` says about a read (or write, if `write`) of `msr`: its first range that holds
/// `msr` decides, and #GP if none does.
pub open spec fn lookup(t: Seq<(u32, u32, Kind, Kind)>, msr: u32, write: bool) -> Kind
    decreases t.len(),
{
    if t.len() == 0 {
        Kind::Gp
    } else if t[0].0 <= msr <= t[0].1 {
        if write {
            t[0].3
        } else {
            t[0].2
        }
    } else {
        lookup(t.drop_first(), msr, write)
    }
}

/// The ranges of `t` are nonempty, in increasing order, and disjoint.
pub open spec fn sorted(t: Seq<(u32, u32, Kind, Kind)>) -> bool
    decreases t.len(),
{
    t.len() == 0 || (t[0].0 <= t[0].1 && (t.len() == 1 || t[0].1 < t[1].0) && sorted(
        t.drop_first(),
    ))
}

/// What hv does with the root's read (or write, if `write`) of MSR `msr`.
pub open spec fn kind(msr: u32, write: bool) -> Kind {
    lookup(TABLE@, msr, write)
}

/// The root's MSR accesses that exit to hv: all but the native ones.
pub open spec fn exits(msr: u32, write: bool) -> bool {
    kind(msr, write) != Kind::Native
}

/// No range of `t` holds an MSR in `lo..=hi`.
pub open spec fn avoids(t: Seq<(u32, u32, Kind, Kind)>, lo: u32, hi: u32) -> bool
    decreases t.len(),
{
    t.len() == 0 || ((t[0].1 < lo || hi < t[0].0) && avoids(t.drop_first(), lo, hi))
}

/// The first range of `t` that meets `lo..=hi` holds all of it, with kinds `read` and `written`.
pub open spec fn decides(
    t: Seq<(u32, u32, Kind, Kind)>,
    lo: u32,
    hi: u32,
    read: Kind,
    written: Kind,
) -> bool
    decreases t.len(),
{
    t.len() > 0 && if t[0].1 < lo || hi < t[0].0 {
        decides(t.drop_first(), lo, hi, read, written)
    } else {
        t[0].0 <= lo && hi <= t[0].1 && t[0].2 == read && t[0].3 == written
    }
}

} // verus!
