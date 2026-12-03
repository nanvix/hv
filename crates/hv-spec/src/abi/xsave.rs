// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state, as GET_VP_STATE and SET_VP_STATE carry it (docs/abi.md): the
//! compacted format of the VP's XSAVE components, E(v), which its CPUID table enables among those
//! that a child may enable. hv keeps one such area per VP, which its world switch saves and
//! restores with E(v) as the requested-feature bitmap.
//!
//! The model keeps XMM0 to XMM15, which the register calls reach too, as registers, so that the
//! two kinds of call agree on them, and everything else of the area as one model-only register,
//! `XSAVE_REST`: an integer whose little-endian bytes are the area's, with the XMM registers'
//! bytes, XSTATE_BV's SSE bit, and XCOMP_BV, which E(v) fixes, zeroed, and MXCSR as XRSTORS loads
//! it. The area's layout is the CPU's (`layout`): the sizes and alignments of the components come
//! from the CPU's CPUID leaf 0Dh, which a child's CPUID table must report unchanged. The same
//! layout gives the area sizes that CPUID reports for the VP's XCR0 and IA32_XSS (`super::cpuid`).
use vstd::prelude::*;

use hv_abi_verus::policy::XSAVE_COMPONENTS;

use super::decode::vp::xmm;
use super::decode::{le_u32, le_u64, le_u128};
use super::encode::le_bytes;
use super::reg_value;
use crate::prim::*;
use crate::state::CpuidKey;

verus! {

/// The XSAVE components that a child may enable, hv-abi's `policy::XSAVE_COMPONENTS` (hv-vp's
/// `switch::CHILD_XSTATE`): x87, SSE, AVX, AVX-512's opmask, ZMM_Hi256, and Hi16_ZMM, and PKRU.
/// All are user components, so a child's IA32_XSS is 0 in v0.
pub spec const CHILD_XSTATE: u64 = XSAVE_COMPONENTS;

/// The highest component of `CHILD_XSTATE`.
pub spec const LAST_COMPONENT: nat = 9;

/// The highest component that XCR0 or IA32_XSS can enable: bit 63 of each is reserved.
pub spec const MAX_COMPONENT: nat = 62;

/// CPUID.(0Dh, `c`) for XSAVE component `c`, from 2 to `MAX_COMPONENT`, on the platform's CPUs:
/// EAX is the component's size, EBX its offset in the standard format, and ECX[1] whether the
/// compacted format aligns it to 64 bytes. That's the layout that XSAVE and XSAVES write. It's
/// the same on every CPU, which Linux requires too, so the model assumes it and it names no CPU.
/// hypercall-core and root-vmx define it, against hv-hwspec.
#[verifier::opaque]
pub open spec fn layout(c: nat) -> (nat, nat, nat, nat) {
    arbitrary::<spec_fn(nat) -> (nat, nat, nat, nat)>()(c)
}

/// The model-only register that holds a VP's XSAVE state but its XMM registers. It's 2^32, above
/// every TLFS register name, a 32-bit number, so GET_VP_REGISTERS and SET_VP_REGISTERS, whose
/// decoding reads 4-byte names, never reach it: only the state calls do.
pub spec const XSAVE_REST: RegId = 0x1_0000_0000;

/// The size of the legacy area and the XSAVE header, where a compacted area's components start.
pub spec const HEADER_END: nat = 576;

/// What CPUID table `table` gives for leaf `leaf` and subleaf `subleaf`: its entry for both, or
/// else for the leaf and any subleaf, or zeros (`exit::cpuid_result`'s table).
pub open spec fn table_result(
    table: Map<CpuidKey, (nat, nat, nat, nat)>,
    leaf: nat,
    subleaf: nat,
) -> (nat, nat, nat, nat) {
    let exact = CpuidKey { leaf, subleaf: Some(subleaf) };
    let any = CpuidKey { leaf, subleaf: None };
    if table.contains_key(exact) {
        table[exact]
    } else if table.contains_key(any) {
        table[any]
    } else {
        (0, 0, 0, 0)
    }
}

/// The XSAVE components that CPUID table `table` enables, E: x87 and SSE, which every VP has, and
/// those that leaf 0Dh, subleaf 0, reports in EAX, among those that a child may enable.
pub open spec fn features(table: Map<CpuidKey, (nat, nat, nat, nat)>) -> u64 {
    (3u64 | table_result(table, 0xd, 0).0 as u64) & CHILD_XSTATE
}

/// Component `c` is in components `e`.
pub open spec fn has(e: u64, c: nat) -> bool {
    e & (1u64 << c as u64) != 0
}

/// `n` rounded up to a multiple of 64.
pub open spec fn align64(n: nat) -> nat {
    if n % 64 == 0 {
        n
    } else {
        (n + 64 - n % 64) as nat
    }
}

/// The end of a compacted area with components `e` whose components below `c` end at `end`:
/// each component from `c` to `MAX_COMPONENT` in `e`, in order, takes its size, from an offset
/// aligned to 64 bytes if its layout says so.
pub open spec fn area_end(e: u64, c: nat, end: nat) -> nat
    decreases MAX_COMPONENT + 1 - c,
{
    if c > MAX_COMPONENT {
        end
    } else if has(e, c) {
        let (size, _, flags, _) = layout(c);
        let start = if flags as u64 & 2 != 0 {
            align64(end)
        } else {
            end
        };
        area_end(e, c + 1, start + size)
    } else {
        area_end(e, c + 1, end)
    }
}

/// The size of a compacted area with components `e`: CPUID.(0Dh, 1):EBX while XCR0 | IA32_XSS
/// is `e`.
pub open spec fn area_size(e: u64) -> nat {
    area_end(e, 2, HEADER_END)
}

/// The end of a standard-format area with components `e` whose components below `c` end by
/// `end`: each component from `c` to `MAX_COMPONENT` in `e` ends at its offset plus its size.
pub open spec fn standard_end(e: u64, c: nat, end: nat) -> nat
    decreases MAX_COMPONENT + 1 - c,
{
    if c > MAX_COMPONENT {
        end
    } else if has(e, c) {
        let (size, offset, _, _) = layout(c);
        standard_end(
            e,
            c + 1,
            if offset + size > end {
                offset + size
            } else {
                end
            },
        )
    } else {
        standard_end(e, c + 1, end)
    }
}

/// The size of a standard-format area with components `e`, as XSAVE writes it: CPUID.(0Dh, 0):EBX
/// while XCR0 is `e`.
pub open spec fn standard_size(e: u64) -> nat {
    standard_end(e, 2, HEADER_END)
}

/// XCOMP_BV of a compacted area with components `e`: the components, and bit 63.
pub open spec fn xcomp_bv(e: u64) -> u64 {
    e | 0x8000_0000_0000_0000
}

/// XSAVE state `state` is an area with components `e` that XRSTORS takes: it holds the area, its
/// header names the compacted format of `e` and only components of `e`, and its reserved header
/// bytes are zero. MXCSR's bytes set no reserved bit (every CPU with XSAVES supports DAZ, so its
/// MXCSR_MASK is FFFFh), even where XSTATE_BV's SSE bit is clear and XRSTORS ignores them: a
/// stricter check than XRSTORS's, so that hv can check the areas that it holds without reading
/// their headers. No area that XSAVES writes fails it, as these bytes only ever hold a value that
/// MXCSR held.
pub open spec fn area_valid(e: u64, state: Seq<u8>) -> bool {
    &&& state.len() >= area_size(e)
    &&& le_u64(state, 520) == xcomp_bv(e)
    &&& le_u64(state, 512) & !e == 0
    &&& forall|k: int| 528 <= k < 576 ==> state[k] == 0
    &&& le_u32(state, 24) & 0xFFFF_0000 == 0
}

/// The little-endian value of `bytes`.
pub open spec fn le_value(bytes: Seq<u8>) -> nat
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        0
    } else {
        bytes[0] as nat + 256 * le_value(bytes.skip(1))
    }
}

/// Byte `k` of an area is an XMM register's: bytes 160 to 415 of the legacy area.
pub open spec fn xmm_byte(k: int) -> bool {
    160 <= k < 416
}

/// Byte `k` of an area is XCOMP_BV's.
pub open spec fn xcomp_byte(k: int) -> bool {
    520 <= k < 528
}

/// Byte `k` of an area is MXCSR's: bytes 24 to 27 of the legacy area.
pub open spec fn mxcsr_byte(k: int) -> bool {
    24 <= k < 28
}

/// MXCSR's byte `k` of an area, `mxcsr_byte(k)`, for MXCSR's initial value, 1F80h.
pub open spec fn mxcsr_init(k: int) -> u8 {
    if k == 24 {
        0x80
    } else if k == 25 {
        0x1f
    } else {
        0
    }
}

/// `XSAVE_REST`'s value for area `state` with components `e`: its bytes, with the XMM registers',
/// XCOMP_BV, and XSTATE_BV's SSE bit zeroed. If that bit is clear, MXCSR's bytes are those of its
/// initial value, 1F80h: XRSTORS loads that value then, and XSAVES clears the bit only when MXCSR
/// holds it, without writing these bytes, as with the XMM registers (`xmms`).
pub open spec fn rest(e: u64, state: Seq<u8>) -> nat {
    let sse = le_u64(state, 512) & 2 != 0;
    le_value(
        Seq::new(
            area_size(e),
            |k: int|
                if xmm_byte(k) || xcomp_byte(k) {
                    0
                } else if k == 512 {
                    state[k] & 0xfd
                } else if mxcsr_byte(k) && !sse {
                    mxcsr_init(k)
                } else {
                    state[k]
                },
        ),
    )
}

/// The XMM registers of area `state`: their bytes there if XSTATE_BV's SSE bit is set, and zeros,
/// SSE's initial configuration, otherwise.
pub open spec fn xmms(state: Seq<u8>) -> Regs {
    let sse = le_u64(state, 512) & 2 != 0;
    Map::new(
        Set::<nat>::range(xmm(0), xmm(16)),
        |id: RegId|
            if sse {
                le_u128(state, 160 + 16 * (id - xmm(0))) as int
            } else {
                0
            },
    )
}

/// The area with components `e` that registers `regs` hold: `XSAVE_REST`'s bytes, with the XMM
/// registers' bytes from `regs`, XSTATE_BV's SSE bit set, and XCOMP_BV for `e`.
pub open spec fn area(e: u64, regs: Regs) -> Seq<u8> {
    let rest = le_bytes(reg_value(regs, XSAVE_REST) as nat, area_size(e));
    Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) {
                let n = ((k - 160) / 16) as nat;
                le_bytes(reg_value(regs, xmm(n)) as nat, 16)[(k - 160) % 16]
            } else if xcomp_byte(k) {
                le_bytes(xcomp_bv(e) as nat, 8)[k - 520]
            } else if k == 512 {
                rest[k] | 2
            } else {
                rest[k]
            },
    )
}

/// CPUID.(0Dh, 1):EAX[4]: XFD, which v0 hides from children (an owner decision): hv neither
/// switches IA32_XFD for them nor intercepts it.
pub spec const XFD: u64 = 0x10;

/// Whether CPUID entry `result` for leaf 0Dh and subleaf `key` keeps the XSAVE area's layout the
/// CPU's and its components a child's: subleaf 0 enables only components that a child may enable
/// and the CPU supports, and none in XCR0's upper half; subleaf 1 reports only the CPU's XSAVE
/// instructions but XFD, and no supervisor component, since IA32_XSS is 0; the subleaf of a
/// component that a child may enable is the CPU's `layout`, the one that XSAVE writes; and every
/// other subleaf is zeros, as `cpu_support` reports it, since a child can't enable that component.
/// An entry for every subleaf is refused.
pub open spec fn leaf_0d_supported(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    match key.subleaf {
        Some(subleaf) => {
            let cpu = super::cpu_support((0xd, subleaf));
            if subleaf == 0 {
                &&& result.0 as u64 & !(CHILD_XSTATE & cpu.0 as u64) == 0
                &&& result.3 == 0
            } else if subleaf == 1 {
                &&& result.0 as u64 & !(cpu.0 as u64 & !XFD) == 0
                &&& result.2 == 0
                &&& result.3 == 0
            } else if subleaf <= LAST_COMPONENT && has(CHILD_XSTATE, subleaf) {
                result == layout(subleaf)
            } else {
                result == (0nat, 0nat, 0nat, 0nat)
            }
        },
        None => false,
    }
}

} // verus!
