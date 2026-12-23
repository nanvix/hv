// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's VPs may hold and see: the register values that hv takes, within the limits that
//! each VP's CPUID table sets, the MSRs that hv can handle for a child, and the CPUID results that
//! hv can virtualize and accepts (`cpuid`).

use vstd::prelude::*;

use hv_abi_verus::policy::{HANDLEABLE_MSRS, HYPERVISOR_MSRS};
use hv_abi_verus::policy::{
    MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, hypercall_msr,
    reference_tsc_msr,
};
use hv_abi_verus::register::held_events;
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_partition::ports::spec::{keeps_page_of, keeps_tsc_page_of, msr_set};
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::registers;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::proofs::lemma_handleable_msrs;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::{default_msrs, handleable_msrs};
#[cfg(verus_only)]
use hv_spec::hypercall::vp::page_registers;
use hv_spec::state::CpuidKey;
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;
use values::*;

use crate::child::mtrr::answered;
#[cfg(verus_only)]
use crate::child::mtrr::proofs::lemma_answered;

pub mod cpuid;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
pub mod values;

pub use cpuid::{allowed, supported};

verus! {

/// Whether register `n` of a VP with CPUID table `cpuid` may hold `value` (hv-abi's
/// `value_valid`): the registers that hold only zero in v0 (`abi::zero_only`: the internal activity
/// state, the TSC deadline, pending event 1, and the CET registers) hold only zero, and the other
/// registers the values that `register_value_valid` allows for the table.
pub open spec fn value_valid(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    n: nat,
    value: int,
) -> bool {
    if abi::zero_only(n) {
        value == 0
    } else {
        abi::register_value_valid(cpuid, n, value)
    }
}

/// What a VP's CPUID table lets its registers hold (`spec::limits_ok`). The port keeps them
/// beside the table, so that checking a register's value reads no table.
#[derive(Clone, Copy)]
pub struct Limits {
    /// The XSAVE components that the table enables (hv-spec's `xsave::features`).
    pub features: u64,
    /// The CR4 bits that the table allows.
    pub cr4: u64,
    /// The EFER bits that the table allows.
    pub efer: u64,
    /// The linear-address width.
    pub linear: u8,
    /// The physical-address width, MAXPHYADDR.
    pub physical: u8,
    /// The table reports LAM, whose bits CR3 may then set.
    pub lam: bool,
    /// The table reports MTRRs.
    pub mtrr: bool,
    /// The table reports RDTSCP or RDPID, which read IA32_TSC_AUX.
    pub tsc_aux: bool,
}

/// The limits of a new VP's empty CPUID table (`spec::lemma_limits_reset`): x87 and SSE, CR4's
/// bits 10:0, no EFER bit, 48-bit linear and 36-bit physical addresses, and none of LAM, the
/// MTRRs, RDTSCP, and RDPID.
pub const RESET_LIMITS: Limits = Limits {
    features: 3,
    cr4: 0x7ff,
    efer: 0,
    linear: 48,
    physical: 36,
    lam: false,
    mtrr: false,
    tsc_aux: false,
};

impl Limits {
    /// Whether these limits are `other`.
    pub fn same(&self, other: &Limits) -> (r: bool)
        ensures
            r == (*self == *other),
    {
        self.features == other.features && self.cr4 == other.cr4 && self.efer == other.efer
            && self.linear == other.linear && self.physical == other.physical && self.lam
            == other.lam && self.mtrr == other.mtrr && self.tsc_aux == other.tsc_aux
    }
}

/// Whether register `n` of a VP whose CPUID table `cpuid` sets `limits` may hold `value`: one of
/// v0's registers, or of the partition's synthetic MSRs', which take any 64-bit value but the
/// hypercall MSR's and the reference TSC MSR's reserved bits, or the pending interruption's PIC
/// origin, which takes 0 or 1, or of the held events', which take any value but the reserved bits.
/// STAR's bits 31:0 are reserved where `star_low_reserved` says, the rule of the CPUs that run the
/// VPs.
pub fn check(
    limits: &Limits,
    n: u32,
    value: u128,
    star_low_reserved: bool,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        limits_ok(cpuid, *limits),
        star_low_reserved == abi::star_low_reserved(),
        known_register(n as nat) || page_registers().contains(n as nat) || n
            == name::PENDING_INTERRUPTION_ORIGIN.0 || abi::held::names().contains(n as nat),
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    proof {
        lemma_limits_ok(cpuid, *limits);
    }
    if n == name::PENDING_INTERRUPTION_ORIGIN.0 {
        proof {
            registers::proofs::lemma_origin_valid(cpuid, value as int);
        }
        return value < 2;
    }
    if n == name::HELD_EVENTS0.0 || n == name::HELD_EVENTS1.0 {
        proof {
            registers::proofs::lemma_held_valid(cpuid, n as nat, value as int);
        }
        return n == name::HELD_EVENTS1.0 || value & held_events::RESERVED == 0;
    }
    if n == name::HYPERCALL.0 {
        proof {
            reveal(abi::register_value_valid);
        }
        return value <= u64::MAX as u128 && value as u64 & hypercall_msr::RESERVED == 0;
    } else if n == name::GUEST_OS_ID.0 {
        proof {
            reveal(abi::register_value_valid);
        }
        return value <= u64::MAX as u128;
    } else if n == name::REFERENCE_TSC.0 {
        proof {
            reveal(abi::register_value_valid);
        }
        return value <= u64::MAX as u128 && value as u64 & reference_tsc_msr::RESERVED == 0;
    }
    if n < name::XMM0.0 {
        check_events(n, value, Ghost(cpuid))
    } else if n < name::ES.0 {
        check_controls(limits, n, value, Ghost(cpuid))
    } else if n < name::TSC.0 {
        check_segments(limits.linear, n, value, Ghost(cpuid))
    } else {
        check_msrs(limits, n, value, star_low_reserved, Ghost(cpuid))
    }
}

/// `check` for the activity state, the pending events and debug exceptions, the interrupt state,
/// and the general registers.
fn check_events(
    n: u32,
    value: u128,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        known_register(n as nat),
        n < name::XMM0.0,
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    proof {
        reveal(abi::register_value_valid);
    }
    if n == name::PENDING_INTERRUPTION.0 {
        pending_interruption(value)
    } else if n == name::PENDING_EVENT0.0 {
        pending_exception(value)
    } else if n == name::PENDING_DEBUG_EXCEPTION.0 {
        value < 0x20
    } else if n == name::INTERRUPT_STATE.0 {
        value < 4
    } else if n == name::INTERNAL_ACTIVITY_STATE.0 || n == name::PENDING_EVENT1.0 {
        value == 0
    } else if n == name::RFLAGS.0 {
        value < BOUND64 && value as u64 & 0xffff_ffff_ffc0_8028 == 0 && value as u64 & 2 != 0
    } else {
        value < BOUND64
    }
}

/// `check` for the XMM, control, and debug registers.
fn check_controls(
    limits: &Limits,
    n: u32,
    value: u128,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        limits_ok(cpuid, *limits),
        known_register(n as nat),
        name::XMM0.0 <= n < name::ES.0,
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    proof {
        reveal(abi::register_value_valid);
        lemma_limits_ok(cpuid, *limits);
    }
    if n < name::CR0.0 {
        return true;
    } else if value >= BOUND64 {
        return false;
    }
    let v = value as u64;
    if n == name::CR0.0 {
        let pe_ok = v & 0x8000_0000 == 0 || v & 1 != 0;
        let cd_ok = v & 0x2000_0000 == 0 || v & 0x4000_0000 != 0;
        v & !0xe005_003f == 0 && pe_ok && cd_ok
    } else if n == name::CR3.0 {
        let lam: u64 = if limits.lam {
            0x6000_0000_0000_0000
        } else {
            0
        };
        below(v & !lam, limits.physical)
    } else if n == name::CR4.0 {
        v & !limits.cr4 == 0
    } else if n == name::CR8.0 {
        v < 0x10
    } else if n == name::XFEM.0 {
        let sse_ok = v & 4 == 0 || v & 2 != 0;
        let avx512_ok = v & 0xe0 == 0 || v & 0xe0 == 0xe0 && v & 4 != 0;
        v & !limits.features == 0 && v & 1 != 0 && sse_ok && avx512_ok
    } else if n == name::DR6.0 || n == name::DR7.0 {
        v < 0x1_0000_0000
    } else {
        true
    }
}

/// `check` for the segment and table registers, whose bases are canonical for linear-address
/// width `linear`.
fn check_segments(
    linear: u8,
    n: u32,
    value: u128,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        linear as nat == registers::linear_width(cpuid),
        known_register(n as nat),
        name::ES.0 <= n < name::TSC.0,
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    proof {
        reveal(abi::register_value_valid);
    }
    if n <= name::DS.0 {
        segment_register(value, false, linear, Ghost(cpuid))
    } else if n <= name::TR.0 {
        segment_register(value, true, linear, Ghost(cpuid))
    } else {
        table_register(value, linear, Ghost(cpuid))
    }
}

/// `check` for the MSRs.
fn check_msrs(
    limits: &Limits,
    n: u32,
    value: u128,
    star_low_reserved: bool,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        limits_ok(cpuid, *limits),
        star_low_reserved == abi::star_low_reserved(),
        known_register(n as nat),
        name::TSC.0 <= n,
    ensures
        ok == value_valid(cpuid, n as nat, value as int),
{
    proof {
        reveal(abi::register_value_valid);
        lemma_limits_ok(cpuid, *limits);
    }
    if n == name::TSC_AUX.0 {
        return value < 0x1_0000_0000 && (value == 0 || limits.tsc_aux);
    } else if n >= name::XSS.0 {
        return value == 0;
    } else if n >= name::MTRR_DEF_TYPE.0 {
        return mtrr(limits, n, value, Ghost(cpuid));
    } else if value >= BOUND64 {
        return false;
    }
    let v = value as u64;
    if n == name::EFER.0 {
        v & !limits.efer == 0
    } else if n == name::PAT.0 {
        memory_types(v, 8, true)
    } else if n == name::SYSENTER_CS.0 || n == name::SFMASK.0 {
        v < 0x1_0000_0000
    } else if n == name::STAR.0 {
        !star_low_reserved || v & 0xffff_ffff == 0
    } else if n == name::TSC.0 {
        true
    } else {
        canonical(v, limits.linear)
    }
}

/// Whether MTRR `n` of a VP whose CPUID table `cpuid` sets `limits` may hold `value`
/// (`registers::mtrr_valid`): a 64-bit value that `mtrr_allows` allows.
fn mtrr(
    limits: &Limits,
    n: u32,
    value: u128,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        limits_ok(cpuid, *limits),
        known_register(n as nat),
        name::MTRR_DEF_TYPE.0 <= n < name::TSC_AUX.0,
    ensures
        ok == registers::mtrr_valid(cpuid, n as nat, value as int),
{
    proof {
        lemma_limits_ok(cpuid, *limits);
    }
    if value >= BOUND64 {
        return false;
    }
    proof {
        lemma_mtrr_allowed(cpuid, *limits, n, value as u64);
    }
    mtrr_allows(limits, n, value as u64)
}

/// Whether MTRR `n` of a VP whose CPUID table sets `limits` may hold the 64-bit value `v`
/// (`spec::mtrr_allowed`), which is hv-spec's `registers::mtrr_valid` for that table
/// (`spec::lemma_mtrr_allowed`): the values that SetVpRegisters takes, and that a child's WRMSR
/// takes where hv answers its MTRRs (`child::mtrr`).
pub fn mtrr_allows(limits: &Limits, n: u32, v: u64) -> (ok: bool)
    ensures
        ok == mtrr_allowed(*limits, n, v),
{
    if !limits.mtrr {
        v == 0
    } else if n == name::MTRR_DEF_TYPE.0 {
        v & !0xcff == 0 && memory_types(v, 1, false)
    } else if n < name::MTRR_PHYS_MASK0.0 {
        v & 0xf00 == 0 && memory_types(v, 1, false) && below(v, limits.physical)
    } else if n < name::MTRR_FIX64K_00000.0 {
        v & 0x7ff == 0 && below(v, limits.physical)
    } else {
        memory_types(v, 8, false)
    }
}

/// Whether hv can handle every MSR from `first` to `last`.
pub fn handles(first: u32, last: u32) -> (r: bool)
    requires
        first <= last,
    ensures
        r == forall|m: nat| first <= m <= last ==> #[trigger] handleable_msrs().contains(m),
{
    let mut m = first;
    loop
        invariant
            first <= m <= last,
            forall|x: nat| first <= x < m ==> #[trigger] handleable_msrs().contains(x),
        decreases last - m,
    {
        if !handleable(m) {
            return false;
        } else if m == last {
            return true;
        }
        m += 1;
    }
}

/// Whether hv can handle MSR `m`.
fn handleable(m: u32) -> (r: bool)
    ensures
        r == handleable_msrs().contains(m as nat),
{
    let mut k: usize = 0;
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len(),
            forall|j: int| 0 <= j < k ==> HANDLEABLE_MSRS@[j] != m,
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        if HANDLEABLE_MSRS[k] == m {
            proof {
                lemma_handleable_msrs(m as nat);
                assert(HANDLEABLE_MSRS@[k as int] as nat == m as nat);
            }
            return true;
        }
        k += 1;
    }
    proof {
        lemma_handleable_msrs(m as nat);
    }
    false
}

/// The policy word of a new child, which holds every MSR that hv can handle but the fast paths'
/// (hv-spec's `default_msrs`): a bit for each of hv-abi's `HANDLEABLE_MSRS` but the synthetic MSRs
/// in the hypervisor range and fast path 5's MSRs (`child::mtrr::answered`), which a VMM opts into.
// The comparisons spell the hypervisor range as `default_msrs` states it.
#[allow(clippy::manual_range_contains)]
pub fn default() -> (w: u64)
    ensures
        policy_holds(w, default_msrs()),
{
    let mut w: u64 = 0;
    let mut k: usize = 0;
    proof {
        assert(0u64 >> 0u64 == 0) by (bit_vector);
    }
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len() <= 64,
            w >> k as u64 == 0,
            forall|j: int| 0 <= j < k ==> #[trigger] bit_holds(w, j, default_msrs()),
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        let m = HANDLEABLE_MSRS[k];
        let held = (m < HYPERVISOR_MSRS.first || m > HYPERVISOR_MSRS.last) && !answered(m);
        let ghost before = w;
        if held {
            w |= 1 << k as u64;
        }
        proof {
            lemma_handleable_msrs(m as nat);
            lemma_answered(m);
            reveal(default_msrs);
            reveal(handleable_at);
            lemma_bits_step(before, w, k as u64, held, default_msrs());
        }
        k += 1;
    }
    proof {
        reveal(handleable_len);
    }
    w
}

/// The policy word of the MSRs of `ranges`, each from its first MSR to its last: bit `k` for
/// hv-abi's `HANDLEABLE_MSRS[k]` if a range holds it.
pub fn bits(ranges: &[(u32, u32)]) -> (w: u64)
    ensures
        policy_holds(w, msr_set(ranges@)),
{
    let mut w: u64 = 0;
    let mut k: usize = 0;
    proof {
        assert(0u64 >> 0u64 == 0) by (bit_vector);
    }
    while k < HANDLEABLE_MSRS.len()
        invariant
            k <= HANDLEABLE_MSRS@.len() <= 64,
            w >> k as u64 == 0,
            forall|j: int| 0 <= j < k ==> #[trigger] bit_holds(w, j, msr_set(ranges@)),
        decreases HANDLEABLE_MSRS@.len() - k,
    {
        let held = holds(ranges, HANDLEABLE_MSRS[k]);
        let ghost before = w;
        if held {
            w |= 1 << k as u64;
        }
        proof {
            reveal(handleable_at);
            lemma_bits_step(before, w, k as u64, held, msr_set(ranges@));
        }
        k += 1;
    }
    proof {
        reveal(handleable_len);
    }
    w
}

/// Whether hv keeps the hypercall page of a child whose MSR policy is `ranges`, each from its first
/// MSR to its last: whether they hold the page's MSRs (hv-partition's `keeps_page_of`).
pub fn keeps_page(ranges: &[(u32, u32)]) -> (r: bool)
    ensures
        r == keeps_page_of(Some(msr_set(ranges@))),
{
    proof {
        super::proofs::lemma_page_msrs();
    }
    holds(ranges, MSR_GUEST_OS_ID) && holds(ranges, MSR_HYPERCALL)
}

/// Whether hv keeps the reference TSC page of a child whose MSR policy is `ranges`, each from its
/// first MSR to its last: whether they hold reference time's MSRs (hv-partition's
/// `keeps_tsc_page_of`).
pub fn keeps_tsc_page(ranges: &[(u32, u32)]) -> (r: bool)
    ensures
        r == keeps_tsc_page_of(Some(msr_set(ranges@))),
{
    proof {
        super::proofs::lemma_tsc_page_msrs();
    }
    holds(ranges, MSR_TIME_REF_COUNT) && holds(ranges, MSR_REFERENCE_TSC)
}

/// Whether a range of `ranges` holds MSR `m`.
fn holds(ranges: &[(u32, u32)], m: u32) -> (r: bool)
    ensures
        r == msr_set(ranges@).contains(m as nat),
{
    let mut found = false;
    let mut r: usize = 0;
    while r < ranges.len()
        invariant
            r <= ranges.len(),
            found == msr_set(ranges@.take(r as int)).contains(m as nat),
        decreases ranges.len() - r,
    {
        proof {
            lemma_msr_set_take(ranges@, r as int);
        }
        if ranges[r].0 <= m && m <= ranges[r].1 {
            found = true;
        }
        r += 1;
    }
    proof {
        assert(ranges@.take(ranges.len() as int) =~= ranges@);
    }
    found
}

} // verus!
