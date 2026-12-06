// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the `APIC` state reports.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, read_allows};
use hv_hwspec::lapic::regs::Reg;

verus! {

/// Whether `s` is the `APIC` state of registers `a`, in x2APIC mode (if `x2apic`) or in xAPIC
/// mode, with a pending NMI if `nmi` (docs/abi.md, "Stage B"). A globally disabled APIC reports
/// its state as xAPIC mode reads it, so `x2apic` is set only in x2APIC mode. Its 44 dwords are
/// TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`'s, each register as the mode reads it:
/// - the ID, the version, the LDR, the DFR (0 in x2APIC mode, which has none), and the SVR;
/// - the ISR, the TMR, and the IRR, eight words each, with IRR bit 2 set for a pending NMI;
/// - the ESR, and the ICR's high and low halves, the low half's delivery status clear;
/// - the LVT's timer, thermal, performance-counter, LINT0, LINT1, and error entries, then 0
///   for the CMCI entry, which the vLAPIC doesn't have;
/// - the errors detected since the last ESR write;
/// - 0 for the timer's counts and divide configuration, and for the remote-read register.
pub open spec fn state_allows(a: Apic, x2apic: bool, nmi: bool, s: Seq<u32>) -> bool {
    &&& s.len() == 44
    &&& read_allows(a, Reg::Id, x2apic, s[0] as u64)
    &&& read_allows(a, Reg::Version, x2apic, s[1] as u64)
    &&& read_allows(a, Reg::Ldr, x2apic, s[2] as u64)
    &&& s[3] == if x2apic {
        0u32
    } else {
        a.dfr | 0x0fff_ffff
    }
    &&& read_allows(a, Reg::Svr, x2apic, s[4] as u64)
    &&& forall|j: int|
        5 <= j < 13 ==> read_allows(a, Reg::Isr((j - 5) as u8), x2apic, (#[trigger] s[j]) as u64)
    &&& forall|j: int|
        13 <= j < 21 ==> read_allows(a, Reg::Tmr((j - 13) as u8), x2apic, (#[trigger] s[j]) as u64)
    &&& exists|w: u32|
        read_allows(a, Reg::Irr(0), x2apic, w as u64) && s[21] == if nmi {
            w | 4
        } else {
            w
        }
    &&& forall|j: int|
        22 <= j < 29 ==> read_allows(a, Reg::Irr((j - 21) as u8), x2apic, (#[trigger] s[j]) as u64)
    &&& read_allows(a, Reg::Esr, x2apic, s[29] as u64)
    &&& s[30] == (a.icr >> 32u64) as u32
    &&& s[31] == if x2apic {
        a.icr as u32
    } else {
        (a.icr & 0xffff_efff) as u32
    }
    &&& forall|j: int| 32 <= j < 38 ==> #[trigger] s[j] == a.lvt[j - 31]
    &&& s[38] == 0 && s[39] == a.ints.errors
    &&& s[40] == 0 && s[41] == 0 && s[42] == 0 && s[43] == 0
}

} // verus!
