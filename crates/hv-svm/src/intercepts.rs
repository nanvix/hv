// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The intercept vectors (§15.9, Table B-1, 000h to 014h): the six words of a VMCB's control area
//! whose bits make events and instructions exit. hv-virt's intercepts map onto them one to one
//! (`Vectors::of`). Every VMCB also intercepts what no guest of hv's may run (`ALWAYS3`, `ALWAYS4`):
//! - CPUID, XSETBV, and INVD, which always exit on VMX, and physical INITs and triple faults
//!   (shutdown events);
//! - port I/O and MSR accesses, through the permission maps (`filter`);
//! - the SVM instructions VMRUN, which VMRUN's checks require, VMMCALL, VMLOAD, VMSAVE, STGI, CLGI,
//!   SKINIT, and INVLPGA: every guest runs with EFER.SVME set, so an SVM instruction that a guest
//!   ran would act on the host's state;
//! - SMIs, so that SMM runs in hv's context once hv sets GIF again, rather than in the guest's;
//! - RDPRU, which reads the CPU's MPERF and APERF counters whatever the MSR policy says.
//!
//! The control block adds the CR0 and CR4 intercepts that hv's ownership of their bits needs, and
//! the events layer the IRET and VINTR intercepts of its windows.

use hv_virt::caps::Intercepts;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Vector 0 (000h), bit 8: reads of CR8.
pub const CR8_READ: u32 = 1 << 8;

/// Vector 0, bit 24: writes of CR8, LOCK MOV CR0 included, which AMD's processors run as MOV CR8.
pub const CR8_WRITE: u32 = 1 << 24;

/// Vector 2 (008h), bit 1: #DB.
pub const DB: u32 = 1 << 1;

/// Vector 2, bit 2: the NMI's vector, which isn't an exception's.
pub const NMI_VECTOR: u32 = 1 << 2;

/// Vector 3 (00Ch), bit 0: physical interrupts (INTR).
pub const INTR: u32 = 1 << 0;

/// Vector 3, bit 1: physical NMIs.
pub const NMI: u32 = 1 << 1;

/// Vector 3, bit 15: RDPMC.
pub const RDPMC: u32 = 1 << 15;

/// Vector 3, bit 23: PAUSE.
pub const PAUSE: u32 = 1 << 23;

/// Vector 3, bit 24: HLT.
pub const HLT: u32 = 1 << 24;

/// Vector 4 (010h), bit 8: ICEBP (INT1).
pub const ICEBP: u32 = 1 << 8;

/// Vector 4, bit 9: WBINVD and WBNOINVD.
pub const WBINVD: u32 = 1 << 9;

/// Vector 4, bit 10: MONITOR and MONITORX.
pub const MONITOR: u32 = 1 << 10;

/// Vector 4, bit 11: MWAIT and MWAITX, whether or not the monitor is armed.
pub const MWAIT: u32 = 1 << 11;

/// The intercepts of vector 3 that every VMCB sets: SMI (bit 2), INIT (3), CPUID (18), INVD (22),
/// INVLPGA (26), port I/O through the IOPM (IOIO_PROT, 27), MSR accesses through the MSRPM
/// (MSR_PROT, 28), and shutdown events (31).
pub const ALWAYS3: u32 = 0x9c44_000c;

/// The intercepts of vector 4 that every VMCB sets: VMRUN (bit 0), VMMCALL (1), VMLOAD (2), VMSAVE
/// (3), STGI (4), CLGI (5), SKINIT (6), XSETBV (13), and RDPRU (14).
pub const ALWAYS4: u32 = 0x607f;

/// A VMCB's intercept vectors, in `vmcb::Control`'s order: CR accesses, DR accesses, exceptions,
/// and vectors 3, 4, and 5.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vectors {
    pub cr: u32,
    pub dr: u32,
    pub exceptions: u32,
    pub misc1: u32,
    pub misc2: u32,
    pub misc3: u32,
}

impl Vectors {
    /// The vectors that intercept what `x` does, and what every VMCB intercepts
    /// (`spec::vectors`):
    /// - each of hv-virt's intercepts by its own bits (`spec::intercepts`), but exception vector 2,
    ///   since NMIs exit by `x.nmi` alone;
    /// - ICEBP exactly where #DB exits, so that INT1 exits as the #DB that it raises, as on VMX;
    /// - no DR access, and nothing of vector 5.
    pub fn of(x: Intercepts) -> (v: Vectors)
        ensures
            v == spec::vectors(x),
            spec::intercepts(v) == (Intercepts { exceptions: x.exceptions & !NMI_VECTOR, ..x }),
            spec::always(v),
            (v.misc2 & ICEBP != 0) == (x.exceptions & DB != 0),
    {
        proof {
            proofs::lemma_vectors(x);
        }
        let icebp = x.exceptions & DB != 0;
        let interrupts = when(x.external_interrupt, INTR) | when(x.nmi, NMI);
        let instructions = when(x.rdpmc, RDPMC) | when(x.pause, PAUSE) | when(x.hlt, HLT);
        let idle = when(x.monitor, MONITOR) | when(x.mwait, MWAIT);
        Vectors {
            cr: when(x.cr8, CR8_READ | CR8_WRITE),
            dr: 0,
            exceptions: x.exceptions & !NMI_VECTOR,
            misc1: ALWAYS3 | interrupts | instructions,
            misc2: ALWAYS4 | when(icebp, ICEBP) | when(x.wbinvd, WBINVD) | idle,
            misc3: 0,
        }
    }
}

/// `bits` when `on`, and 0 otherwise (`spec::flag`).
fn when(on: bool, bits: u32) -> (r: u32)
    ensures
        r == spec::flag(on, bits),
{
    if on {
        bits
    } else {
        0
    }
}

} // verus!
