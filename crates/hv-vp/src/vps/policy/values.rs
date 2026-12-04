// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Checks of single register values, one for each rule of hv-spec's `registers::valid` that takes
//! more than a comparison: pending events, segment and table registers, canonical addresses,
//! address widths, and memory types.

use vstd::prelude::*;

use hv_abi_verus::register::pending_interruption as pending;
#[cfg(verus_only)]
use hv_spec::abi::registers;
use hv_spec::state::CpuidKey;
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use vstd::arithmetic::power2::pow2;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// 2^64, the bound of a 64-bit register's values.
pub const BOUND64: u128 = 0x1_0000_0000_0000_0000;

/// Whether `value` is a pending interruption that VM entry can inject
/// (`registers::interruption_valid`).
pub fn pending_interruption(value: u128) -> (ok: bool)
    ensures
        ok == registers::interruption_valid(value as int),
{
    if value >= BOUND64 {
        return false;
    }
    let v = value as u64;
    proof {
        lemma_interruption_fields(v);
    }
    if v & 1 == 0 {
        return v == 0;
    }
    let kind = (v >> 1) & 7;
    let deliver = v & 0x10 != 0;
    let length = (v >> 5) & 0xf;
    let vector = (v >> 16) & 0xffff;
    let error = v >> 32;
    let fits = if kind == pending::EXTERNAL_INTERRUPT as u64 {
        vector >= 16
    } else if kind == pending::NMI as u64 {
        vector == 2
    } else if kind == pending::EXCEPTION as u64 {
        vector < 32 && vector != 2
    } else if kind == pending::PRIVILEGED_SOFTWARE_EXCEPTION as u64 {
        vector == 1
    } else if kind == pending::SOFTWARE_EXCEPTION as u64 {
        vector == 3 || vector == 4
    } else {
        kind == pending::SOFTWARE_INTERRUPT as u64
    };
    let length_ok = if kind >= pending::SOFTWARE_INTERRUPT as u64 {
        length >= 1
    } else {
        length == 0
    };
    let error_ok = if deliver {
        kind == pending::EXCEPTION as u64 && error_code(vector) && error < 0x1_0000
    } else {
        error == 0
    };
    (v >> 9) & 0x7f == 0 && fits && vector < 0x100 && error_ok && length_ok
}

/// Whether `value` is an exception that hv can deliver (`registers::exception_valid`).
pub fn pending_exception(value: u128) -> (ok: bool)
    ensures
        ok == registers::exception_valid(value as int),
{
    proof {
        lemma_exception_fields(value);
    }
    if value & 1 == 0 {
        return value == 0;
    }
    let vector = ((value >> 16) & 0xffff) as u64;
    let error = (value >> 32) & 0xffff_ffff;
    let error_ok = if value & 0x100 != 0 {
        error_code(vector) && error < 0x1_0000
    } else {
        error == 0
    };
    let parameter_ok = vector == 1 || vector == 14 || value >> 64 == 0;
    (value >> 1) & 0x7f == 0 && (value >> 9) & 0x7f == 0 && vector < 32 && vector != 2 && error_ok
        && parameter_ok
}

/// Whether exception `vector` pushes an error code (`registers::error_code_vector`).
fn error_code(vector: u64) -> (r: bool)
    ensures
        r == registers::error_code_vector(vector as int),
{
    vector == 8 || (10..=14).contains(&vector) || vector == 17
}

/// Whether `value` is a segment register value that hv can load (`registers::segment_valid`),
/// whose base, if `wide`, is canonical for linear-address width `linear`, CPUID table `cpuid`'s.
pub fn segment_register(
    value: u128,
    wide: bool,
    linear: u8,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        linear as nat == registers::linear_width(cpuid),
    ensures
        ok == registers::segment_valid(cpuid, value as int, wide),
{
    proof {
        lemma_segment_fields(value);
    }
    let base = value as u64;
    let limit = (value >> 64) as u32;
    let attributes = (value >> 112) as u16;
    let granular = attributes & 0x8000 != 0;
    let base_ok = if wide {
        canonical(base, linear)
    } else {
        base < 0x1_0000_0000
    };
    let limit_ok = (limit & 0xfff == 0xfff || !granular) && (limit >> 20 == 0 || granular);
    attributes & 0x80 == 0 || attributes & 0xf00 == 0 && limit_ok && base_ok
}

/// Whether `value` is a GDTR or IDTR value that hv can load (`registers::table_valid`), whose base
/// is canonical for linear-address width `linear`, CPUID table `cpuid`'s.
pub fn table_register(
    value: u128,
    linear: u8,
    Ghost(cpuid): Ghost<Map<CpuidKey, (nat, nat, nat, nat)>>,
) -> (ok: bool)
    requires
        linear as nat == registers::linear_width(cpuid),
    ensures
        ok == registers::table_valid(cpuid, value as int),
{
    proof {
        lemma_table_fields(value);
    }
    value & 0xffff_ffff_ffff == 0 && canonical((value >> 64) as u64, linear)
}

/// Whether `x` is canonical for linear-address width `width` (`registers::canonical`).
pub fn canonical(x: u64, width: u8) -> (ok: bool)
    requires
        width >= 1,
    ensures
        ok == registers::canonical(x as int, width as nat),
{
    let s = width - 1;
    if s >= 64 {
        proof {
            lemma_pow2_wide(s as nat);
        }
        true
    } else {
        proof {
            lemma_half(s as u64);
        }
        let half = 1u64 << s as u64;
        x < half || x > u64::MAX - half
    }
}

/// Whether `x` is below 2^`width`.
pub fn below(x: u64, width: u8) -> (ok: bool)
    ensures
        ok == ((x as int) < pow2(width as nat)),
{
    if width >= 64 {
        proof {
            lemma_pow2_wide(width as nat);
        }
        true
    } else {
        proof {
            lemma_below(x, width as u64);
        }
        x >> width as u64 == 0
    }
}

/// Whether the `n` low bytes of `v` are memory types, UC- included if `pat`
/// (`registers::memory_types`).
pub fn memory_types(v: u64, n: u32, pat: bool) -> (ok: bool)
    ensures
        ok == registers::memory_types(v as int, n as nat, pat),
{
    let mut x = v;
    let mut k = n;
    while k > 0
        invariant
            registers::memory_types(v as int, n as nat, pat) == registers::memory_types(
                x as int,
                k as nat,
                pat,
            ),
        decreases k,
    {
        let byte = x % 0x100;
        if !(byte == 0 || byte == 1 || (4..=6).contains(&byte) || pat && byte == 7) {
            return false;
        }
        x /= 0x100;
        k -= 1;
    }
    true
}

} // verus!
