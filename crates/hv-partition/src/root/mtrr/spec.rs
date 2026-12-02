// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The root's MTRRs, as values.
pub struct MtrrsView {
    /// IA32_MTRRCAP as the root reads it.
    pub cap: u64,
    pub def_type: u64,
    /// The fixed-range MTRRs in address order.
    pub fixed: Seq<u64>,
    /// IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn at 2n and 2n + 1.
    pub variable: Seq<u64>,
    pub maxphyaddr: u64,
}

impl View for Mtrrs {
    type V = MtrrsView;

    open(super) spec fn view(&self) -> MtrrsView {
        MtrrsView {
            cap: self.cap,
            def_type: self.def_type,
            fixed: self.fixed@,
            variable: self.variable@,
            maxphyaddr: self.maxphyaddr,
        }
    }
}

impl Mtrrs {
    /// MAXPHYADDR is a width that physical addresses can have, and the root has no more variable
    /// ranges than the shadow holds.
    pub open(super) spec fn wf(&self) -> bool {
        32 <= self.maxphyaddr <= 52 && self.cap & CAP_VCNT <= MAX_VARIABLE
    }
}

/// The shadow at boot, from the CPU's MTRRs: IA32_MTRRCAP keeps the variable-range count, at
/// most `MAX_VARIABLE`, fixed ranges, and write combining, but not the SMRR or other capabilities.
pub open spec fn boot(
    cap: u64,
    def_type: u64,
    fixed: Seq<u64>,
    variable: Seq<u64>,
    maxphyaddr: u64,
) -> MtrrsView {
    let vcnt = if cap & CAP_VCNT > MAX_VARIABLE {
        MAX_VARIABLE
    } else {
        cap & CAP_VCNT
    };
    MtrrsView { cap: (cap & (CAP_FIX | CAP_WC)) | vcnt, def_type, fixed, variable, maxphyaddr }
}

/// The index of fixed-range MTRR `msr` among the fixed ranges.
pub open spec fn fixed_index(msr: u32) -> Option<usize> {
    if msr == FIX64K_00000 {
        Some(0)
    } else if msr == FIX16K_80000 {
        Some(1)
    } else if msr == FIX16K_A0000 {
        Some(2)
    } else if FIX4K_C0000 <= msr < FIX4K_C0000 + 8 {
        Some((msr - FIX4K_C0000 + 3) as usize)
    } else {
        None
    }
}

/// The index of variable-range MTRR `msr` among the variable ranges' MSRs, if the capabilities
/// `cap` give the root its range.
pub open spec fn variable_index(cap: u64, msr: u32) -> Option<usize> {
    if PHYSBASE0 <= msr && (msr - PHYSBASE0) / 2 < cap & CAP_VCNT {
        Some((msr - PHYSBASE0) as usize)
    } else {
        None
    }
}

/// What the root reads from MTRR `msr`, or `None` (#GP) if it doesn't have it: fixed ranges
/// exist only with the FIX capability, and variable ranges only up to the count.
pub open spec fn read(s: MtrrsView, msr: u32) -> Option<u64> {
    if msr == MTRRCAP {
        Some(s.cap)
    } else if msr == DEF_TYPE {
        Some(s.def_type)
    } else if fixed_index(msr) is Some {
        if s.cap & CAP_FIX != 0 {
            Some(s.fixed[fixed_index(msr)->0 as int])
        } else {
            None
        }
    } else if variable_index(s.cap, msr) is Some {
        Some(s.variable[variable_index(s.cap, msr)->0 as int])
    } else {
        None
    }
}

/// Whether `t` encodes a memory type that an MTRR can hold: UC, WT, WP, WB, and WC if the
/// capabilities `cap` include it (SDM Vol. 3A §14.11.1, Table 14-8).
pub open spec fn valid_type(cap: u64, t: u64) -> bool {
    t == 0 || (t == 1 && cap & CAP_WC != 0) || t == 4 || t == 5 || t == 6
}

/// Byte `i` of `value`.
pub open spec fn byte(value: u64, i: u64) -> u64 {
    (value >> (i * 8)) & 0xff
}

/// Whether every byte of fixed-range MTRR value `value` encodes a memory type.
pub open spec fn valid_fixed(cap: u64, value: u64) -> bool {
    forall|i: u64| i < 8 ==> #[trigger] valid_type(cap, byte(value, i))
}

/// Whether the root may write `value` to MTRR `msr` (§14.11.2): IA32_MTRR_DEF_TYPE has the type
/// in bits 7:0 and FE and E in bits 10 and 11; each byte of a fixed-range MTRR is a type;
/// IA32_MTRR_PHYSBASEn has the type in bits 7:0, and IA32_MTRR_PHYSMASKn the valid flag in bit 11;
/// and their other bits below MAXPHYADDR are an address from bit 12 up. Every other bit is
/// reserved, IA32_MTRRCAP is read-only, and an MTRR the root doesn't have can't be written.
pub open spec fn valid(s: MtrrsView, msr: u32, value: u64) -> bool {
    if msr == DEF_TYPE {
        value & !0xcff == 0 && valid_type(s.cap, value & 0xff)
    } else if fixed_index(msr) is Some {
        s.cap & CAP_FIX != 0 && valid_fixed(s.cap, value)
    } else if variable_index(s.cap, msr) is Some {
        if msr & 1 == 0 {
            value & 0xf00 == 0 && value >> s.maxphyaddr == 0 && valid_type(s.cap, value & 0xff)
        } else {
            value & 0x7ff == 0 && value >> s.maxphyaddr == 0
        }
    } else {
        false
    }
}

/// The shadow once MTRR `msr` holds `value`.
pub open spec fn written(s: MtrrsView, msr: u32, value: u64) -> MtrrsView {
    if msr == DEF_TYPE {
        MtrrsView { def_type: value, ..s }
    } else if fixed_index(msr) is Some {
        MtrrsView { fixed: s.fixed.update(fixed_index(msr)->0 as int, value), ..s }
    } else {
        MtrrsView { variable: s.variable.update(variable_index(s.cap, msr)->0 as int, value), ..s }
    }
}

/// What the root's write of `value` to MTRR `msr` does to shadow `s`.
pub open spec fn write_outcome(s: MtrrsView, msr: u32, value: u64) -> Write {
    if !valid(s, msr, value) {
        Write::Gp
    } else if read(s, msr) == Some(value) {
        Write::Unchanged
    } else {
        Write::Changed
    }
}

} // verus!
