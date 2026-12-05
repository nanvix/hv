// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's MSR policy guarantees.

use vstd::prelude::*;

use super::spec::{avoids, decides, lookup, sorted, table};
use super::*;

verus! {

/// The MSRs that hv hides never reach the hardware from the root, so the root can't point the
/// hardware at memory that EPT doesn't confine or reconfigure what hv relies on: the VMX
/// capabilities, SMM's monitor control, SGX's launch-enclave hashes, the debug store and PEBS,
/// Processor Trace, FRED, the SMRRs and PRMRRs, hardware feedback, and TME's exclusion range raise
/// #GP.
pub proof fn lemma_hidden(msr: u32, write: bool)
    requires
        0x480 <= msr <= 0x493 || msr == 0x9b || 0x8c <= msr <= 0x8f || msr == 0x600 || 0x3f1 <= msr
            <= 0x3f7 || 0x560 <= msr <= 0x58f || 0x1cc <= msr <= 0x1d4 || 0x1f2 <= msr <= 0x1f5
            || 0x17d0 <= msr <= 0x17d2 || 0x983 <= msr <= 0x984,
    ensures
        table(msr, write) == Gp,
{
    assert(avoids(TABLE@, 0x480, 0x493) && avoids(TABLE@, 0x9b, 0x9b)) by (compute);
    assert(avoids(TABLE@, 0x8c, 0x8f) && avoids(TABLE@, 0x600, 0x600)) by (compute);
    assert(avoids(TABLE@, 0x3f1, 0x3f7) && avoids(TABLE@, 0x560, 0x58f)) by (compute);
    assert(avoids(TABLE@, 0x1cc, 0x1d4) && avoids(TABLE@, 0x1f2, 0x1f5)) by (compute);
    assert(avoids(TABLE@, 0x17d0, 0x17d2) && avoids(TABLE@, 0x983, 0x984)) by (compute);
    if 0x480 <= msr <= 0x493 {
        lemma_gap(TABLE@, 0x480, 0x493, msr, write);
    } else if msr == 0x9b {
        lemma_gap(TABLE@, 0x9b, 0x9b, msr, write);
    } else if 0x8c <= msr <= 0x8f {
        lemma_gap(TABLE@, 0x8c, 0x8f, msr, write);
    } else if msr == 0x600 {
        lemma_gap(TABLE@, 0x600, 0x600, msr, write);
    } else if 0x3f1 <= msr <= 0x3f7 {
        lemma_gap(TABLE@, 0x3f1, 0x3f7, msr, write);
    } else if 0x560 <= msr <= 0x58f {
        lemma_gap(TABLE@, 0x560, 0x58f, msr, write);
    } else if 0x1cc <= msr <= 0x1d4 {
        lemma_gap(TABLE@, 0x1cc, 0x1d4, msr, write);
    } else if 0x1f2 <= msr <= 0x1f5 {
        lemma_gap(TABLE@, 0x1f2, 0x1f5, msr, write);
    } else if 0x17d0 <= msr <= 0x17d2 {
        lemma_gap(TABLE@, 0x17d0, 0x17d2, msr, write);
    } else {
        lemma_gap(TABLE@, 0x983, 0x984, msr, write);
    }
}

/// AMD's MSRs never reach the hardware from the root: the table lists neither TSC_RATIO
/// (C000_0104H) nor any of AMD's system MSRs (C001_0000H to C001_1FFFH), so they raise #GP. They
/// include every AMD MSR that hv-spec seals or whose bits it pins (`intercepts::sealed`,
/// `intercepts::pinned`).
pub proof fn lemma_amd(msr: u32, write: bool)
    requires
        msr == 0xc000_0104 || 0xc001_0000 <= msr <= 0xc001_1fff,
    ensures
        table(msr, write) == Gp,
{
    assert(avoids(TABLE@, 0xc000_0104, 0xc000_0104)) by (compute);
    assert(avoids(TABLE@, 0xc001_0000, 0xc001_1fff)) by (compute);
    if msr == 0xc000_0104 {
        lemma_gap(TABLE@, 0xc000_0104, 0xc000_0104, msr, write);
    } else {
        lemma_gap(TABLE@, 0xc001_0000, 0xc001_1fff, msr, write);
    }
}

/// The MSRs that hv virtualizes reach their handlers, and writes to their read-only ones raise
/// #GP.
pub proof fn lemma_virtualized(msr: u32, write: bool)
    ensures
        table(0x3a, false) == FeatureControl && table(0x3a, true) == Gp,
        table(0x10a, false) == ArchCapabilities && table(0x10a, true) == Gp,
        table(0xcf, false) == CoreCapabilities && table(0xcf, true) == Gp,
        table(0xbd, false) == XapicDisableStatus && table(0xbd, true) == Gp,
        table(0x1b, true) == ApicBase && table(0x79, true) == MicrocodeUpdate,
        table(0x1d9, true) == DebugCtl && table(0xda0, true) == Xss && table(0x830, true) == Icr,
        table(0x1a0, true) == MiscEnable,
        table(0x982, true) == Gp && table(0xfe, false) == Mtrr && table(0xfe, true) == Gp,
        0x200 <= msr <= 0x21f || msr == 0x250 || msr == 0x258 || msr == 0x259 || 0x268 <= msr
            <= 0x26f || msr == 0x2ff ==> table(msr, write) == Mtrr,
{
    assert(table(0x3a, false) == FeatureControl && table(0x3a, true) == Gp) by (compute);
    assert(table(0x10a, false) == ArchCapabilities && table(0x10a, true) == Gp) by (compute);
    assert(table(0xcf, false) == CoreCapabilities && table(0xcf, true) == Gp) by (compute);
    assert(table(0x1a0, true) == MiscEnable) by (compute);
    assert(table(0xbd, false) == XapicDisableStatus && table(0xbd, true) == Gp) by (compute);
    assert(table(0x1b, true) == ApicBase && table(0x79, true) == MicrocodeUpdate) by (compute);
    assert(table(0x1d9, true) == DebugCtl && table(0xda0, true) == Xss) by (compute);
    assert(table(0x830, true) == Icr && table(0x982, true) == Gp) by (compute);
    assert(table(0xfe, false) == Mtrr && table(0xfe, true) == Gp) by (compute);
    assert(decides(TABLE@, 0x200, 0x21f, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x250, 0x250, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x258, 0x259, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x268, 0x26f, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x2ff, 0x2ff, Mtrr, Mtrr)) by (compute);
    if 0x200 <= msr <= 0x21f {
        lemma_decides(TABLE@, 0x200, 0x21f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x250 {
        lemma_decides(TABLE@, 0x250, 0x250, Mtrr, Mtrr, msr, write);
    } else if msr == 0x258 || msr == 0x259 {
        lemma_decides(TABLE@, 0x258, 0x259, Mtrr, Mtrr, msr, write);
    } else if 0x268 <= msr <= 0x26f {
        lemma_decides(TABLE@, 0x268, 0x26f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x2ff {
        lemma_decides(TABLE@, 0x2ff, 0x2ff, Mtrr, Mtrr, msr, write);
    }
}

/// The table is sorted.
pub(super) proof fn lemma_table_sorted()
    ensures
        sorted(TABLE@),
{
    assert(sorted(TABLE@)) by (compute);
}

/// In a sorted table, an MSR below the first range is in none.
pub(super) proof fn lemma_below(t: Seq<(u32, u32, Kind, Kind)>, msr: u32, write: bool)
    requires
        sorted(t),
        t.len() > 0,
        msr < t[0].0,
    ensures
        lookup(t, msr, write) == Gp,
    decreases t.len(),
{
    if t.len() > 1 {
        assert(t.drop_first()[0] == t[1]);
        lemma_below(t.drop_first(), msr, write);
    } else {
        assert(lookup(t.drop_first(), msr, write) == Gp);
    }
}

/// An MSR in a gap of the table is denied.
proof fn lemma_gap(t: Seq<(u32, u32, Kind, Kind)>, lo: u32, hi: u32, msr: u32, write: bool)
    requires
        avoids(t, lo, hi),
        lo <= msr <= hi,
    ensures
        lookup(t, msr, write) == Gp,
    decreases t.len(),
{
    if t.len() > 0 {
        // `avoids` puts the first range outside `lo..=hi`, which holds `msr`, so `lookup` goes on.
        assert(t[0].1 < msr || msr < t[0].0);
        assert(lookup(t, msr, write) == lookup(t.drop_first(), msr, write));
        lemma_gap(t.drop_first(), lo, hi, msr, write);
    }
}

/// An MSR in a range that decides it gets that range's kinds.
proof fn lemma_decides(
    t: Seq<(u32, u32, Kind, Kind)>,
    lo: u32,
    hi: u32,
    read: Kind,
    written: Kind,
    msr: u32,
    write: bool,
)
    requires
        decides(t, lo, hi, read, written),
        lo <= msr <= hi,
    ensures
        lookup(t, msr, write) == if write {
            written
        } else {
            read
        },
    decreases t.len(),
{
    if t[0].1 < lo || hi < t[0].0 {
        lemma_decides(t.drop_first(), lo, hi, read, written, msr, write);
    }
}

} // verus!
