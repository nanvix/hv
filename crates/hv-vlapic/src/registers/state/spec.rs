// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the `APIC` state reports.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::lapic::Lapic;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, read_allows};
use hv_hwspec::lapic::regs::{Lvt, Reg, reserved_bits};

use crate::regs::VERSION;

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
        #![trigger read_allows(a, Reg::Irr(0), x2apic, w as u64)]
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

/// Whether LVT entry `e`'s value `v` sets no reserved bit, and is masked unless the APIC is
/// software-enabled (`enabled`), as the processor forces (§13.4.7.2).
pub open spec fn lvt_valid(v: u32, e: Lvt, enabled: bool) -> bool {
    &&& v as u64 & reserved_bits(Reg::Lvt(e), VERSION) == 0
    &&& enabled || v & 0x1_0000 != 0
}

/// Whether registers `a`, in x2APIC mode (if `x2apic`) or in xAPIC mode, can hold `APIC` state
/// `s` (docs/abi.md, "Stage B"): its ID and version are theirs, as the mode reads them; it sets
/// no reserved bit, the ESR's and the errors' bits 31:8 among them, and no vector below 16 but
/// IRR bit 2, a pending NMI; in x2APIC mode, its LDR is the one that the ID derives, and its DFR
/// 0; in xAPIC mode, its DFR's bits 27:0 are set; its LVT entries are masked while the SVR doesn't
/// enable the APIC; and it holds 0 for the CMCI entry, the counts, the divide configuration, and
/// the remote-read register.
pub open spec fn state_valid(a: Apic, x2apic: bool, s: Seq<u32>) -> bool {
    let enabled = s[4] & 0x100 != 0;
    &&& s.len() == 44
    &&& read_allows(a, Reg::Id, x2apic, s[0] as u64)
    &&& s[1] == a.version
    &&& if x2apic {
        read_allows(a, Reg::Ldr, true, s[2] as u64) && s[3] == 0
    } else {
        s[2] as u64 & reserved_bits(Reg::Ldr, VERSION) == 0 && s[3] & 0x0fff_ffff == 0x0fff_ffff
    }
    &&& s[4] as u64 & reserved_bits(Reg::Svr, VERSION) == 0
    &&& s[5] & 0xffff == 0 && s[13] & 0xffff == 0 && s[21] & 0xfffb == 0
    &&& s[29] & 0xffff_ff00 == 0 && s[39] & 0xffff_ff00 == 0
    &&& s[31] as u64 & reserved_bits(Reg::Icr, VERSION) == 0
    &&& !x2apic ==> s[31] & 0x1000 == 0 && s[30] as u64 & reserved_bits(Reg::IcrHigh, VERSION) == 0
    &&& lvt_valid(s[32], Lvt::Timer, enabled) && lvt_valid(s[33], Lvt::Thermal, enabled)
    &&& lvt_valid(s[34], Lvt::Perf, enabled) && lvt_valid(s[35], Lvt::Lint0, enabled)
    &&& lvt_valid(s[36], Lvt::Lint1, enabled) && lvt_valid(s[37], Lvt::Error, enabled)
    &&& s[38] == 0 && s[40] == 0 && s[41] == 0 && s[42] == 0 && s[43] == 0
}

/// The vector flags that the eight words of `s` from `at` hold: word `k` the flags of vectors 32k
/// to 32k + 31.
pub open spec fn vector_set(s: Seq<u32>, at: int) -> Seq<bool> {
    Seq::new(256, |v: int| bit(s[at + v / 32] as u64, (v % 32) as u64))
}

/// The registers that `APIC` state `s` loads into registers `a`, in x2APIC mode (if `x2apic`) or
/// in xAPIC mode (`Registers::set_state`): the vector registers, the SVR, the errors, the ESR,
/// the ICR, and the LVT from `s`, IRR bit 2 aside, which is the VP's pending NMI, and, in xAPIC
/// mode, the LDR and the DFR's model. The IDs, the version, and the TPR stay, and so do the LDR
/// and the DFR in x2APIC mode, which reads neither.
pub open spec fn loaded(a: Apic, x2apic: bool, s: Seq<u32>) -> Apic {
    Apic {
        ints: Lapic {
            irr: vector_set(s, 21).update(2, false),
            isr: vector_set(s, 5),
            tmr: vector_set(s, 13),
            svr: s[4],
            errors: s[39],
            ..a.ints
        },
        esr: s[29],
        ldr: if x2apic {
            a.ldr
        } else {
            s[2]
        },
        dfr: if x2apic {
            a.dfr
        } else {
            s[3] & 0xf000_0000
        },
        icr: (s[30] as u64) << 32u64 | s[31] as u64,
        lvt: seq![LVT_MASK, s[32], s[33], s[34], s[35], s[36], s[37]],
        ..a
    }
}

} // verus!
