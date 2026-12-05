// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MTRRs (docs/architecture/root-partition.md). With EPT, the processor ignores the
//! MTRRs for the root's accesses, which take their memory types from the identity EPT, and uses
//! them for hv's own. So hv keeps the root's MTRRs as a shadow, which the root reads and writes:
//! a write that changes it changes the memory types that the identity EPT must carry, and hv then
//! updates them on every CPU, with a rendezvous and INVEPT. Linux programs the same MTRRs on every
//! CPU, so one shadow serves the whole root.

use core::fmt;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, and the first variable-range and fixed-range MTRRs:
/// IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn are 200H + 2n and 201H + 2n.
pub const MTRRCAP: u32 = 0xfe;

pub const DEF_TYPE: u32 = 0x2ff;

pub const PHYSBASE0: u32 = 0x200;

pub const FIX64K_00000: u32 = 0x250;

pub const FIX16K_80000: u32 = 0x258;

pub const FIX16K_A0000: u32 = 0x259;

pub const FIX4K_C0000: u32 = 0x268;

/// The variable ranges that the root can have, as many as the MSR policy passes to the shadow.
pub const MAX_VARIABLE: u64 = 16;

/// IA32_MTRRCAP: the variable-range count (bits 7:0), fixed ranges (bit 8), and write combining
/// (bit 10), the only capabilities that the root sees.
pub const CAP_VCNT: u64 = 0xff;

pub const CAP_FIX: u64 = 1 << 8;

pub const CAP_WC: u64 = 1 << 10;

/// What a write to the shadow did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Write {
    /// The write is invalid and raises #GP: a reserved bit, an undefined memory type, or an MTRR
    /// that the root doesn't have. The shadow didn't change.
    Gp,
    /// The MTRR already held the value.
    Unchanged,
    /// The MTRR changed, and with it maybe the root's memory types.
    Changed,
}

/// Why hv refuses to start with the bootstrap processor's MTRRs, which the root's shadow can't
/// hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// IA32_MTRRCAP counts this many variable ranges, more than the root has ([`MAX_VARIABLE`]).
    Variable(u64),
    /// MAXPHYADDR is this many bits, outside the 32 to 52 that the variable ranges' fields take.
    Maxphyaddr(u64),
}

/// The variable ranges that IA32_MTRRCAP `cap` counts, which hv reads at boot, or why hv refuses
/// to start: the root has at most [`MAX_VARIABLE`].
pub fn variable_count(cap: u64) -> (r: Result<u64, Refusal>)
    ensures
        match r {
            Ok(count) => count == cap & CAP_VCNT && count <= MAX_VARIABLE,
            Err(refusal) => refusal == Refusal::Variable(cap & CAP_VCNT) && cap & CAP_VCNT
                > MAX_VARIABLE,
        },
{
    let count = cap & CAP_VCNT;
    if count > MAX_VARIABLE {
        Err(Refusal::Variable(count))
    } else {
        Ok(count)
    }
}

/// The root's MTRRs.
#[derive(Clone, Copy)]
pub struct Mtrrs {
    cap: u64,
    def_type: u64,
    /// IA32_MTRR_FIX64K_00000, IA32_MTRR_FIX16K_80000 and _A0000, and IA32_MTRR_FIX4K_C0000 to
    /// _F8000, in address order.
    fixed: [u64; 11],
    /// IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn, by MSR order: base n at 2n, mask n at 2n + 1.
    variable: [u64; 32],
    /// MAXPHYADDR: PhysBase and PhysMask have bits MAXPHYADDR-1:12.
    maxphyaddr: u64,
}

impl Mtrrs {
    /// The shadow at boot: the CPU's MTRRs, with capabilities `cap` (IA32_MTRRCAP), at most
    /// `MAX_VARIABLE` variable ranges, and MAXPHYADDR `maxphyaddr`, or why hv refuses to start if
    /// MAXPHYADDR isn't between 32 and 52 bits.
    pub fn new(
        cap: u64,
        def_type: u64,
        fixed: [u64; 11],
        variable: [u64; 32],
        maxphyaddr: u64,
    ) -> (r: Result<Mtrrs, Refusal>)
        ensures
            r matches Ok(s) ==> s.wf() && s@ == spec::boot(
                cap,
                def_type,
                fixed@,
                variable@,
                maxphyaddr,
            ),
            r matches Err(refusal) ==> refusal == Refusal::Maxphyaddr(maxphyaddr),
            r is Err <==> !(32 <= maxphyaddr <= 52),
    {
        let narrow = maxphyaddr < 32;
        let wide = maxphyaddr > 52;
        if narrow || wide {
            return Err(Refusal::Maxphyaddr(maxphyaddr));
        }
        let vcnt = if cap & CAP_VCNT > MAX_VARIABLE {
            MAX_VARIABLE
        } else {
            cap & CAP_VCNT
        };
        proof {
            assert(CAP_FIX | CAP_WC == 0x500 && CAP_VCNT == 0xff && MAX_VARIABLE == 16)
                by (compute);
            proofs::lemma_cap(cap, vcnt);
        }
        Ok(Mtrrs { cap: (cap & (CAP_FIX | CAP_WC)) | vcnt, def_type, fixed, variable, maxphyaddr })
    }

    /// What the root reads from MTRR `msr`, or `None` (#GP) if the root doesn't have it.
    pub fn read(&self, msr: u32) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == spec::read(self@, msr),
    {
        if msr == MTRRCAP {
            return Some(self.cap);
        }
        if msr == DEF_TYPE {
            return Some(self.def_type);
        }
        if let Some(i) = fixed_index(msr) {
            if self.cap & CAP_FIX == 0 {
                return None;
            }
            return Some(self.fixed[i]);
        }
        if let Some(i) = variable_index(self.cap, msr) {
            return Some(self.variable[i]);
        }
        None
    }

    /// The root writes `value` to MTRR `msr`.
    pub fn write(&mut self, msr: u32, value: u64) -> (w: Write)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            w == spec::write_outcome(old(self)@, msr, value),
            final(self)@ == if w is Changed {
                spec::written(old(self)@, msr, value)
            } else {
                old(self)@
            },
    {
        if !self.valid(msr, value) {
            return Write::Gp;
        }
        if matches!(self.read(msr), Some(current) if current == value) {
            return Write::Unchanged;
        }
        if msr == DEF_TYPE {
            self.def_type = value;
        } else if let Some(i) = fixed_index(msr) {
            self.fixed[i] = value;
        } else if let Some(i) = variable_index(self.cap, msr) {
            self.variable[i] = value;
        }
        Write::Changed
    }

    /// Whether the root may write `value` to MTRR `msr`.
    fn valid(&self, msr: u32, value: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == spec::valid(self@, msr, value),
    {
        if msr == DEF_TYPE {
            value & !0xcff == 0 && valid_type(self.cap, value & 0xff)
        } else if fixed_index(msr).is_some() {
            self.cap & CAP_FIX != 0 && valid_fixed(self.cap, value)
        } else if variable_index(self.cap, msr).is_some() {
            if msr & 1 == 0 {
                value & 0xf00 == 0 && value >> self.maxphyaddr == 0 && valid_type(
                    self.cap,
                    value & 0xff,
                )
            } else {
                value & 0x7ff == 0 && value >> self.maxphyaddr == 0
            }
        } else {
            false
        }
    }
}

/// The index of fixed-range MTRR `msr` in `Mtrrs::fixed`.
fn fixed_index(msr: u32) -> (r: Option<usize>)
    ensures
        r == spec::fixed_index(msr),
{
    if msr == FIX64K_00000 {
        Some(0)
    } else if msr == FIX16K_80000 {
        Some(1)
    } else if msr == FIX16K_A0000 {
        Some(2)
    } else if msr >= FIX4K_C0000 && msr - FIX4K_C0000 < 8 {
        Some((msr - FIX4K_C0000) as usize + 3)
    } else {
        None
    }
}

/// The index of variable-range MTRR `msr` in `Mtrrs::variable`, if the capabilities `cap` give the
/// root its range.
fn variable_index(cap: u64, msr: u32) -> (r: Option<usize>)
    requires
        cap & CAP_VCNT <= MAX_VARIABLE,
    ensures
        r == spec::variable_index(cap, msr),
{
    if msr >= PHYSBASE0 && (((msr - PHYSBASE0) / 2) as u64) < (cap & CAP_VCNT) {
        Some((msr - PHYSBASE0) as usize)
    } else {
        None
    }
}

/// Whether `t` encodes a memory type that an MTRR can hold, given the capabilities `cap`.
fn valid_type(cap: u64, t: u64) -> (r: bool)
    ensures
        r == spec::valid_type(cap, t),
{
    t == 0 || (t == 1 && cap & CAP_WC != 0) || t == 4 || t == 5 || t == 6
}

/// Whether every byte of fixed-range MTRR value `value` encodes a memory type.
fn valid_fixed(cap: u64, value: u64) -> (r: bool)
    ensures
        r == spec::valid_fixed(cap, value),
{
    let mut i: u64 = 0;
    while i < 8
        invariant
            i <= 8,
            forall|j: u64| j < i ==> #[trigger] spec::valid_type(cap, spec::byte(value, j)),
        decreases 8 - i,
    {
        if !valid_type(cap, (value >> (i * 8)) & 0xff) {
            assert(!spec::valid_type(cap, spec::byte(value, i)));
            return false;
        }
        i += 1;
    }
    true
}

/// The line that hv logs when it refuses to start, after its log's prefix, and that the
/// bare-metal replay predicts. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Variable(count) => {
                write!(
                    f,
                    "hv refuses to start: {count} variable MTRRs, more than the root's \
                     {MAX_VARIABLE}"
                )
            },
            Refusal::Maxphyaddr(bits) => {
                write!(f, "hv refuses to start: MAXPHYADDR is {bits} bits")
            },
        }
    }
}

} // verus!
