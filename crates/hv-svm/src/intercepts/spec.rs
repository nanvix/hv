// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VMCB's intercept vectors intercept of hv-virt's intercepts (Table B-1), and the vectors
//! that the backend builds from them.

use hv_virt::caps::Intercepts;
use vstd::prelude::*;

use super::*;

verus! {

/// `bits` if `on`, and 0 if not.
pub open spec fn flag(on: bool, bits: u32) -> u32 {
    if on {
        bits
    } else {
        0
    }
}

/// The vectors that intercept what `x` does, and what every VMCB intercepts on a CPU that has
/// INVLPGB if `invlpgb`, and on one that doesn't if not (`Vectors::of`).
pub open spec fn vectors(x: Intercepts, invlpgb: bool) -> Vectors {
    let interrupts = flag(x.external_interrupt, INTR) | flag(x.nmi, NMI);
    let instructions = flag(x.rdpmc, RDPMC) | flag(x.pause, PAUSE) | flag(x.hlt, HLT);
    let idle = flag(x.monitor, MONITOR) | flag(x.mwait, MWAIT);
    Vectors {
        cr: flag(x.cr8, CR8_READ | CR8_WRITE),
        dr: 0,
        exceptions: x.exceptions & !NMI_VECTOR,
        misc1: ALWAYS3 | interrupts | instructions,
        misc2: ALWAYS4 | flag(x.exceptions & DB != 0, ICEBP) | flag(x.wbinvd, WBINVD) | idle,
        misc3: flag(invlpgb, INVLPGB),
    }
}

/// What vectors `v` intercept of hv-virt's intercepts, each by its bits in Table B-1: CR8's
/// accesses if both its read and its write intercepts are on, and the exceptions by vector.
pub open spec fn intercepts(v: Vectors) -> Intercepts {
    Intercepts {
        external_interrupt: v.misc1 & INTR != 0,
        nmi: v.misc1 & NMI != 0,
        hlt: v.misc1 & HLT != 0,
        mwait: v.misc2 & MWAIT != 0,
        monitor: v.misc2 & MONITOR != 0,
        pause: v.misc1 & PAUSE != 0,
        wbinvd: v.misc2 & WBINVD != 0,
        rdpmc: v.misc1 & RDPMC != 0,
        cr8: v.cr & CR8_READ != 0 && v.cr & CR8_WRITE != 0,
        exceptions: v.exceptions,
    }
}

/// Vectors `v` intercept what every VMCB intercepts (`ALWAYS3`, `ALWAYS4`), VMRUN among them, and
/// INVLPGB on a CPU that has it (`invlpgb`).
pub open spec fn always(v: Vectors, invlpgb: bool) -> bool {
    &&& v.misc1 & ALWAYS3 == ALWAYS3
    &&& v.misc2 & ALWAYS4 == ALWAYS4
    &&& invlpgb ==> v.misc3 & INVLPGB == INVLPGB
}

} // verus!
