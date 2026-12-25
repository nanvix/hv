// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vectors that the backend builds intercept what hv-virt's intercepts ask, and what every
//! VMCB intercepts.

use hv_virt::caps::Intercepts;
use vstd::prelude::*;

use super::spec::*;
use super::*;

pub mod exits;

verus! {

/// Vectors `vectors(x, invlpgb)` intercept what `x` does, but exception vectors 2 and 9, whose bits
/// they leave clear, and what every VMCB intercepts on a CPU that has INVLPGB if `invlpgb`, ICEBP
/// among it.
pub(super) proof fn lemma_vectors(x: Intercepts, invlpgb: bool)
    ensures
        intercepts(vectors(x, invlpgb)) == (Intercepts {
            exceptions: x.exceptions & !RESERVED_VECTORS,
            ..x
        }),
        always(vectors(x, invlpgb), invlpgb),
{
    assert(INTR == 0x1 && NMI == 0x2 && RDPMC == 0x8000 && PAUSE == 0x80_0000 && HLT == 0x100_0000)
        by (compute_only);
    assert(WBINVD == 0x200 && MONITOR == 0x400 && MWAIT == 0x800) by (compute_only);
    assert(CR8_READ | CR8_WRITE == 0x100_0100 && CR8_READ == 0x100 && CR8_WRITE == 0x100_0000)
        by (compute_only);
    assert(INVLPGB & INVLPGB == INVLPGB) by (compute_only);
    let v = vectors(x, invlpgb);
    let (w, a, b, c, d, e) = (
        v.misc1,
        flag(x.external_interrupt, INTR),
        flag(x.nmi, NMI),
        flag(x.rdpmc, RDPMC),
        flag(x.pause, PAUSE),
        flag(x.hlt, HLT),
    );
    assert({
        &&& (w & 0x1 != 0) == (a != 0)
        &&& (w & 0x2 != 0) == (b != 0)
        &&& (w & 0x8000 != 0) == (c != 0)
        &&& (w & 0x80_0000 != 0) == (d != 0)
        &&& (w & 0x100_0000 != 0) == (e != 0)
        &&& w & 0x9c44_0008 == 0x9c44_0008
    }) by (bit_vector)
        requires
            w == 0x9c44_0008 | (a | b) | (c | d | e),
            a == 0 || a == 0x1,
            b == 0 || b == 0x2,
            c == 0 || c == 0x8000,
            d == 0 || d == 0x80_0000,
            e == 0 || e == 0x100_0000,
    ;
    let (w, f, g, h) = (
        v.misc2,
        flag(x.wbinvd, WBINVD),
        flag(x.monitor, MONITOR),
        flag(x.mwait, MWAIT),
    );
    assert({
        &&& (w & 0x200 != 0) == (f != 0)
        &&& (w & 0x400 != 0) == (g != 0)
        &&& (w & 0x800 != 0) == (h != 0)
        &&& w & 0x617f == 0x617f
    }) by (bit_vector)
        requires
            w == 0x617f | f | (g | h),
            f == 0 || f == 0x200,
            g == 0 || g == 0x400,
            h == 0 || h == 0x800,
    ;
    let w = v.cr;
    assert((w & 0x100 != 0 && w & 0x100_0000 != 0) == (w != 0)) by (bit_vector)
        requires
            w == 0 || w == 0x100_0100,
    ;
}

} // verus!
