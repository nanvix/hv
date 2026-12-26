// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP index and reference time, the enlightenments' fast paths 3 and 4 (docs/abi.md,
//! "Enlightenment fast paths"): the synthetic MSRs that a child's guest reads for its VP's index
//! and the TSC's frequency, and for its partition's reference time, which the reference TSC page
//! lets it compute from its own TSC without an exit. hv answers them for a child whose MSR policy
//! holds them. Reference time follows the guest's TSC, the host's plus the partition's TSC offset,
//! in 100 ns units, as OpenVMM's emulator computes it, and the page publishes the same scale, so the
//! counter agrees with the page (`proofs::lemma_page_agrees`). The counter is monotone in the
//! guest's TSC: it never goes backward while the offset stays the same, except when the guest's TSC
//! wraps at 2^64, and only as far as the guest's TSC itself doesn't go backward
//! (`proofs::lemma_monotonic`). That's arithmetic in the guest's TSC: the model takes any host TSC
//! at each read (`Exit::Msr`), and assumes nothing of how the hardware's moves.
use vstd::prelude::*;

use hv_abi_verus::policy::reference_tsc_msr;
use hv_abi_verus::policy::{
    MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY, MSR_VP_INDEX,
};
use hv_abi_verus::tlfs::REFERENCE_TIME_HZ;

use super::{Exit, ExitInfo, msr_read, msr_refused, msr_written, wrmsr_value};
use crate::abi::U64_RANGE;
use crate::hypercall::partition::tsc_offset_property;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// The rate of a clock of `frequency` Hz that follows a TSC of `hz` Hz: its ticks per TSC tick, a
/// 64.64 fixed-point number, `(frequency << 64) / hz` rounded down, and cut to 64 bits. The cut
/// changes it only for a clock that isn't slower than the TSC. 0 for a TSC of no frequency.
pub open spec fn rate(frequency: nat, hz: nat) -> nat {
    if hz == 0 {
        0
    } else {
        (frequency * U64_RANGE / hz) % U64_RANGE
    }
}

/// The reference TSC page's scale for a TSC of `hz` Hz: the reference time's 100 ns units per TSC
/// tick (`rate`), cut to 64 bits as OpenVMM's emulator cuts it. The cut changes it only for a TSC
/// of 10 MHz or slower, where hv doesn't have fast path 4 (`invariant::inv_platform`).
pub open spec fn scale(hz: nat) -> nat {
    rate(REFERENCE_TIME_HZ as nat, hz)
}

/// Reference time at TSC `tsc`, with scale `scale`: `(tsc * scale) >> 64`.
pub open spec fn scaled(tsc: nat, scale: nat) -> nat {
    tsc * scale / U64_RANGE
}

/// What a guest computes from a reference TSC page with scale `scale` and offset `offset`, at its
/// TSC `tsc`, as the TLFS defines it: `((tsc * scale) >> 64) + offset`.
pub open spec fn page_time(tsc: nat, scale: nat, offset: int) -> int {
    scaled(tsc, scale) as int + offset
}

/// Partition `part`'s guest TSC when the host's reads `tsc`: their sum with the partition's TSC
/// offset, modulo 2^64.
pub open spec fn guest_tsc(part: Partition, tsc: nat) -> nat {
    ((tsc as int + part.props[tsc_offset_property()]) % (U64_RANGE as int)) as nat
}

/// Partition `part`'s reference time when the host's TSC reads `tsc`, on a platform whose TSC runs
/// at `hz` Hz: its guest TSC, scaled.
pub open spec fn reference_time(part: Partition, tsc: nat, hz: nat) -> nat {
    scaled(guest_tsc(part, tsc), scale(hz))
}

/// Reference TSC MSR value `msr` enables the page.
pub open spec fn tsc_page_enabled(msr: nat) -> bool {
    msr as u64 & reference_tsc_msr::ENABLE != 0
}

/// The guest page that reference TSC MSR value `msr` names.
pub open spec fn tsc_page_gfn(msr: nat) -> Gfn {
    (msr as u64 >> reference_tsc_msr::PAGE_SHIFT) as nat
}

/// Reference TSC MSR value `msr`, if it enables partition `part`'s page or moves an enabled one,
/// names a guest page that the partition maps with write access, where hv writes the page: hv
/// writes only bytes that the child could write itself, as for the hypercall page
/// (`exit::page_mapped`).
pub open spec fn tsc_page_mapped(part: Partition, msr: nat) -> bool {
    let old = part.hypercall_page.reference_tsc;
    tsc_page_enabled(msr) && !(tsc_page_enabled(old) && tsc_page_gfn(old) == tsc_page_gfn(msr))
        ==> {
        &&& part.aspace.contains_key(tsc_page_gfn(msr))
        &&& part.aspace[tsc_page_gfn(msr)].perms.write
    }
}

/// Partition `part` takes `msr` into its reference TSC MSR, as the TLFS and OpenVMM's emulator do:
/// it sets no reserved bit, and the MSR has no lock bit. And the page stays where the partition
/// maps a guest page that it can write (`tsc_page_mapped`).
pub open spec fn tsc_page_write_valid(part: Partition, msr: nat) -> bool {
    &&& msr as u64 & reference_tsc_msr::RESERVED == 0
    &&& tsc_page_mapped(part, msr)
}

/// hv keeps partition `part`'s reference TSC page: its MSR policy holds reference time's MSRs.
pub open spec fn keeps_tsc_page(part: Partition) -> bool {
    crate::hypercall::fast_path::msrs(4).subset_of(part.policy.msrs)
}

/// Exit `exit` of VP `v` is a child's access to the VP index's or reference time's MSRs
/// (`time_access`).
pub open spec fn time_exit(v: VpRef, exit: Exit) -> bool {
    match exit {
        Exit::Msr { msr, .. } => v.partition != ROOT && (msr == MSR_VP_INDEX as nat || msr
            == MSR_TSC_FREQUENCY as nat || msr == MSR_TIME_REF_COUNT as nat || msr
            == MSR_REFERENCE_TSC as nat),
        _ => false,
    }
}

/// What VP `v`'s RDMSR of `msr`, one of the VP index's or reference time's MSRs, reads in `s` when
/// the host's TSC reads `tsc`: its index, the TSC's frequency, its partition's reference time, or
/// the partition's reference TSC MSR.
pub open spec fn time_value(s: State, v: VpRef, msr: nat, tsc: nat) -> nat {
    let part = s.partitions[v.partition];
    if msr == MSR_VP_INDEX as nat {
        v.index
    } else if msr == MSR_TSC_FREQUENCY as nat {
        s.platform.tsc_frequency
    } else if msr == MSR_TIME_REF_COUNT as nat {
        reference_time(part, tsc, s.platform.tsc_frequency)
    } else {
        part.hypercall_page.reference_tsc
    }
}

/// VP `v`'s access to MSR `msr`, one of the VP index's or reference time's, with the host's TSC at
/// `tsc`. RDMSR reads `time_value`. WRMSR raises #GP and changes nothing, but to the reference TSC
/// MSR of a value that the partition takes (`tsc_page_write_valid`), which it sets. hv writes the
/// page in place into the guest page that an enabled MSR names when that page changes, with the
/// scale for the platform's TSC (`scale`) and an offset of 0; the model leaves memory contents out.
pub open spec fn time_access(
    s: State,
    v: VpRef,
    msr: nat,
    write: bool,
    tsc: nat,
    info: ExitInfo,
) -> State {
    let part = s.partitions[v.partition];
    let regs = s.vp(v).regs;
    let value = wrmsr_value(regs);
    if !write {
        s.with_vp(v, Vp { regs: msr_read(regs, time_value(s, v, msr, tsc), info), ..s.vp(v) })
    } else if msr != MSR_REFERENCE_TSC as nat || !tsc_page_write_valid(part, value) {
        s.with_vp(v, Vp { regs: msr_refused(regs, info), ..s.vp(v) })
    } else {
        let page = HypercallPage { reference_tsc: value, ..part.hypercall_page };
        let t = s.with_partition(v.partition, Partition { hypercall_page: page, ..part });
        t.with_vp(v, Vp { regs: msr_written(regs, info), ..s.vp(v) })
    }
}

} // verus!
