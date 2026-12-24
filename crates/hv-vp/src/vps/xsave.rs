// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state: the area in its record, in the compacted format of the components
//! that its CPUID table enables, and the table's entries.

use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_ref, ptr_ref};

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_hypercall::page::spec::le_bytes as page_le_bytes;
use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
use hv_partition::partition::vp::page::read_u128;
#[cfg(verus_only)]
use hv_partition::partition::vp::spec::regs_of;
#[cfg(verus_only)]
use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi::decode::le_u64;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xmm, xsave_regs, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::encode::{le_bytes, xsave_state};
#[cfg(verus_only)]
use hv_spec::abi::registers;
#[cfg(verus_only)]
use hv_spec::abi::xsave as layout;
#[cfg(verus_only)]
use hv_spec::abi::{field, reg_value, reset_value};
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{cpuid_allowed, cpuid_reset_regs, pkru_saved};
#[cfg(verus_only)]
use hv_spec::prim::RegId;
#[cfg(verus_only)]
use hv_spec::state::CpuidKey;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
use super::policy::Limits;
#[cfg(verus_only)]
use super::policy::spec::{lemma_limits_ok, limits_ok};
#[cfg(verus_only)]
use super::policy::value_valid;
#[cfg(verus_only)]
use super::regs::Loc;
#[cfg(verus_only)]
use super::regs::proofs::{
    lemma_le_u64_frame, lemma_le_u128_frame, lemma_loc, lemma_sse_bit, lemma_zero_u128,
};
#[cfg(verus_only)]
use super::regs::spec::{agrees, area, lemma_agrees, loc, value, xmm_bits};
use crate::directory::Records;
use crate::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
use crate::switch::CHILD_XSTATE;
#[cfg(verus_only)]
use spec::{
    features_hosted, features_ok, key_of, keys_distinct, lemma_features_ok, lemma_table_kept,
    lemma_table_ok, mxcsr_loaded, pkru_of, reset_bytes, table_ok, xstate_ok,
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The XSAVE components of a new VP, whose CPUID table is empty: x87 and SSE.
pub const RESET_FEATURES: u64 = 3;

/// The XSAVE area of a VP whose CPUID table enables components `e` (hv-spec's `xsave::features`),
/// in its reset state: MXCSR's power-up value, SSE's state present, and XCOMP_BV for `e`.
pub fn reset_area(e: u64) -> (area: XsaveArea)
    ensures
        reset_bytes(e, area@),
{
    proof {
        broadcast use vstd::array::axiom_spec_array_fill_for_copy_type;

    }
    let mut area = [0u8;4096];
    area[24] = 0x80;
    area[25] = 0x1f;
    area[512] = 2;
    let ghost zeroed = area@;
    write_u64(&mut area, 520, e | 0x8000_0000_0000_0000);
    proof {
        assert forall|k: int|
            0 <= k < 4096 && k != 24 && k != 25 && k != 512 && !(520 <= k
                < 528) implies #[trigger] area@[k] == 0 by {
            assert(zeroed[k] == 0);
        }
    }
    area
}

/// The index of the last of the CPUID table `table`'s first `len` entries for `leaf` and `subleaf`
/// if `exact`, or else for `leaf` and every subleaf (`spec::key_of`).
fn last_key(table: &CpuidTable, len: usize, leaf: u32, subleaf: u32, exact: bool) -> (r: Option<
    usize,
>)
    requires
        len <= CPUID_ENTRIES,
    ensures
        match r {
            Some(k) => {
                &&& k < len
                &&& table@[k as int]@.0 == key_of(leaf as nat, subleaf as nat, exact)
                &&& forall|j: int|
                    k < j < len ==> #[trigger] table@[j]@.0 != key_of(
                        leaf as nat,
                        subleaf as nat,
                        exact,
                    )
            },
            None => forall|j: int|
                0 <= j < len ==> #[trigger] table@[j]@.0 != key_of(
                    leaf as nat,
                    subleaf as nat,
                    exact,
                ),
        },
{
    let mut k = len;
    while k > 0
        invariant
            k <= len <= CPUID_ENTRIES,
            forall|j: int|
                k <= j < len ==> #[trigger] table@[j]@.0 != key_of(
                    leaf as nat,
                    subleaf as nat,
                    exact,
                ),
        decreases k,
    {
        k -= 1;
        let t = table[k];
        if t.leaf == leaf && t.significant == exact && (!exact || t.subleaf == subleaf) {
            return Some(k);
        }
    }
    None
}

/// What the CPUID table `table`'s first `len` entries give for `leaf` and `subleaf` (hv-spec's
/// `xsave::table_result`): the results of the last entry for both, or else of the last entry for
/// the leaf and every subleaf, or zeros.
fn table_result_of(table: &CpuidTable, len: usize, leaf: u32, subleaf: u32) -> (r: [u32; 4])
    requires
        len <= CPUID_ENTRIES,
    ensures
        layout::table_result(cpuid_of(table@.take(len as int)), leaf as nat, subleaf as nat) == (
            r[0] as nat,
            r[1] as nat,
            r[2] as nat,
            r[3] as nat,
        ),
{
    let ghost s = table@.take(len as int);
    let ghost exact = key_of(leaf as nat, subleaf as nat, true);
    let ghost any = key_of(leaf as nat, subleaf as nat, false);
    proof {
        assert forall|j: int| 0 <= j < len implies #[trigger] s[j] == table@[j] by {}
    }
    match last_key(table, len, leaf, subleaf, true) {
        Some(k) => {
            proof {
                assert forall|j: int| k < j < s.len() implies #[trigger] s[j]@.0
                    != s[k as int]@.0 by {
                    assert(table@[j]@.0 != exact);
                }
                proofs::lemma_cpuid_of_last(s, k as int);
            }
            table[k].result
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j]@.0 != exact by {
                    assert(table@[j]@.0 != exact);
                }
                proofs::lemma_cpuid_of_absent(s, exact);
            }
            match last_key(table, len, leaf, subleaf, false) {
                Some(k) => {
                    proof {
                        assert forall|j: int| k < j < s.len() implies #[trigger] s[j]@.0
                            != s[k as int]@.0 by {
                            assert(table@[j]@.0 != any);
                        }
                        proofs::lemma_cpuid_of_last(s, k as int);
                    }
                    table[k].result
                },
                None => {
                    proof {
                        assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j]@.0
                            != any by {
                            assert(table@[j]@.0 != any);
                        }
                        proofs::lemma_cpuid_of_absent(s, any);
                    }
                    [0u32, 0, 0, 0]
                },
            }
        },
    }
}

/// The XSAVE components that the CPUID table `table`'s first `len` entries enable (hv-spec's
/// `xsave::features`): x87 and SSE, and those of leaf 0Dh, subleaf 0, EAX, that a child may
/// enable.
fn table_features(table: &CpuidTable, len: usize) -> (e: u64)
    requires
        len <= CPUID_ENTRIES,
    ensures
        e == layout::features(cpuid_of(table@.take(len as int))),
{
    let r = table_result_of(table, len, 0xd, 0);
    (3 | r[0] as u64) & CHILD_XSTATE
}

/// Whether bit `bit` of `word` is set: hv-spec's `field(word, bit, 2)` is 1.
fn bit_set(word: u32, bit: u32) -> (r: bool)
    requires
        bit < 32,
    ensures
        r == (field(word as nat, bit as nat, 2) == 1),
{
    proof {
        proofs::lemma_field_bit(word, bit);
    }
    word & (1u32 << bit) != 0
}

/// `bits` if `on`, and none otherwise (hv-spec's `registers::gate`).
fn gate(on: bool, bits: u64) -> (r: u64)
    ensures
        r == registers::gate(on, bits),
{
    if on {
        bits
    } else {
        0
    }
}

/// The size of a compacted XSAVE area with components `e`, which a child may enable (hv-spec's
/// `xsave::area_size`): the legacy area and the XSAVE header, and then each component from 2 on
/// in `e`, in order, with the CPU's size for it, from an offset aligned to 64 bytes if the CPU says
/// so (CPUID leaf 0Dh).
fn area_size<B: ControlBlock, M: Blocks<B>>(e: u64) -> (n: u64)
    requires
        e & !CHILD_XSTATE == 0,
    ensures
        n == layout::area_size(e),
{
    let mut end: u64 = 576;
    let mut c: u64 = 2;
    while c <= 9
        invariant
            2 <= c <= 10,
            e & !CHILD_XSTATE == 0,
            layout::area_end(e, c as nat, end as nat) == layout::area_size(e),
            end <= 576 + (c - 2) * 0x1_0000_003f,
        decreases 10 - c,
    {
        if e & (1u64 << c) != 0 {
            let r = M::cpuid(0xd, c as u32);
            let flags = r[2];
            proof {
                assert(e & !0x2e7u64 == 0 && e & (1u64 << c) != 0 ==> 0x2e7u64 & (1u64 << c) != 0)
                    by (bit_vector);
                proofs::lemma_component(c as nat, r);
                assert(((flags as u64) & 2 != 0) == (flags & 2 != 0)) by (bit_vector);
            }
            if flags & 2 != 0 {
                let m = end + 63;
                proof {
                    proofs::lemma_align64(end, m);
                }
                end = m & !63u64;
            }
            end += r[0] as u64;
        }
        c += 1;
    }
    proof {
        proofs::lemma_area_end_past(e, 10, end as nat);
    }
    end
}

/// The size, in bytes, of the XSAVE state of VP `vp`, whose components are `features`
/// (hv-spec's `xsave_size`). It fits a page.
pub fn size<B: ControlBlock, M: Blocks<B>>(features: u64, Ghost(vp): Ghost<Vp>) -> (n: u64)
    requires
        features_ok(vp.cpuid, features),
    ensures
        n as nat == xsave_size(vp),
        n <= PAGE_SIZE,
{
    proof {
        lemma_features_ok(vp.cpuid, features);
        proofs::lemma_features_within(vp.cpuid);
        reveal(xsave_size);
    }
    area_size::<B, M>(features)
}

/// The value of register `n` among the register page's dirty fields `dirty`: that of the last field
/// for it, which replaces the others (`regs_of`).
fn last_dirty(dirty: &[(u32, u128)], n: u32) -> (r: Option<u128>)
    ensures
        r matches Some(v) ==> regs_of(dirty@).contains_key(n as nat) && regs_of(dirty@)[n as nat]
            == v as int,
        r is None ==> !regs_of(dirty@).contains_key(n as nat),
{
    let mut k = dirty.len();
    while k > 0
        invariant
            k <= dirty@.len(),
            forall|j: int| k <= j < dirty@.len() ==> #[trigger] dirty@[j].0 != n,
        decreases k,
    {
        k -= 1;
        if dirty[k].0 == n {
            proof {
                proofs::lemma_regs_of_last(dirty@, k as int);
            }
            return Some(dirty[k].1);
        }
    }
    proof {
        proofs::lemma_regs_of_absent(dirty@, n as nat);
    }
    None
}

/// The value of XMM register `x` that `write` writes for VP `vp`, whose XSAVE area `src` holds SSE's
/// state if `sse`, with the register page's dirty fields `dirty`: the last dirty field's for the
/// register, else the area's, which are zeros, SSE's initial configuration, without SSE's state.
fn xmm_value(
    src: &XsaveArea,
    sse: bool,
    dirty: &[(u32, u128)],
    x: usize,
    Ghost(vp): Ghost<Vp>,
) -> (v: u128)
    requires
        x < 16,
        sse == (le_u64(src@, 512) & 2 != 0),
        reg_value(vp.regs, xmm(x as nat)) == xmm_bits(src@, x as int),
    ensures
        v as int == reg_value(vp.regs.union_prefer_right(regs_of(dirty@)), xmm(x as nat)),
{
    proof {
        assert(xmm(x as nat) == (name::XMM0.0 + x as u32) as nat);
    }
    match last_dirty(dirty, name::XMM0.0 + x as u32) {
        Some(v) => v,
        None => if sse {
            read_u128(src, 160 + 16 * x)
        } else {
            0
        },
    }
}

/// Writes the XSAVE state of VP `vp`, whose record is `rec` and whose components are `features`,
/// with the registers `dirty`, by name and value, in place of its own, to the start of root page
/// `page`, by page number: hv-spec's `xsave_state`. It returns the bytes that it wrote: the area's,
/// with each XMM register's value, SSE's state in XSTATE_BV, and XCOMP_BV for `features`. Where the
/// area leaves SSE's state out, MXCSR's bytes are those of 1F80h, the value that XRSTORS loads then.
///
/// # Safety
///
/// `page` is the root's RAM, which the partition table checks against its frame table.
pub unsafe fn write<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    features: u64,
    dirty: &[(u32, u128)],
    page: u64,
    Ghost(vp): Ghost<Vp>,
) -> (r: Ghost<Seq<u8>>)
    requires
        agrees(vp, features, *rec),
        features_ok(vp.cpuid, features),
        rec.areas::<M>(),
    ensures
        r@ == xsave_state(vp, vp.regs.union_prefer_right(regs_of(dirty@))),
{
    let ghost regs = vp.regs.union_prefer_right(regs_of(dirty@));
    proof {
        lemma_features_ok(vp.cpuid, features);
        proofs::lemma_features_within(vp.cpuid);
        proofs::lemma_area_end_grows(features, 2, 576);
        lemma_agrees(vp, features, *rec);
    }
    let size = area_size::<B, M>(features) as usize;
    let src: &XsaveArea = ptr_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow()),
    );
    proof {
        assert forall|n: nat| n < 16 implies #[trigger] reg_value(vp.regs, xmm(n)) == xmm_bits(
            src@,
            n as int,
        ) by {
            assert(known_register(xmm(n)) && xmm(n) != TSC);
            assert(loc(xmm(n)) == Loc::Xmm(n as usize));
        }
    }
    let sse = read_u64(src, 512) & 2 != 0;
    let mut out: XsaveArea = *src;
    let mut x: usize = 0;
    while x < 16
        invariant
            x <= 16,
            out@.len() == 4096,
            src@.len() == 4096,
            regs == vp.regs.union_prefer_right(regs_of(dirty@)),
            sse == (le_u64(src@, 512) & 2 != 0),
            forall|n: nat|
                n < 16 ==> #[trigger] reg_value(vp.regs, xmm(n)) == xmm_bits(src@, n as int),
            forall|i: int|
                0 <= i < 4096 && !(160 <= i < 160 + 16 * x) ==> #[trigger] out@[i] == src@[i],
            forall|i: int|
                160 <= i < 160 + 16 * x ==> #[trigger] out@[i] == le_bytes(
                    reg_value(regs, xmm(((i - 160) / 16) as nat)) as nat,
                    16,
                )[(i - 160) % 16],
        decreases 16 - x,
    {
        let value = xmm_value(src, sse, dirty, x, Ghost(vp));
        let off = 160 + 16 * x;
        let ghost before = out@;
        write_u64(&mut out, off, value as u64);
        let ghost mid = out@;
        write_u64(&mut out, off + 8, (value >> 64u128) as u64);
        proof {
            proofs::lemma_xmm_bytes(before, mid, out@, x as int, value);
        }
        x += 1;
    }
    if !sse {
        out[24] = 0x80;
        out[25] = 0x1f;
        out[26] = 0;
        out[27] = 0;
    }
    let b = out[512];
    out[512] = b | 2;
    let ghost xmms = out@;
    let xcomp = features | 0x8000_0000_0000_0000;
    write_u64(&mut out, 520, xcomp);
    let bytes = vstd::slice::slice_subrange(out.as_slice(), 0, size);
    // SAFETY: the caller vouches that `page` is the root's RAM.
    unsafe { M::write_root(page, bytes) };
    proof {
        lemma_features_ok(vp.cpuid, features);
        lemma_agrees(vp, features, *rec);
        proofs::lemma_regs_of_absent(dirty@, layout::XSAVE_REST);
        assert(reg_value(regs, layout::XSAVE_REST) == layout::rest(features, src@));
        assert forall|i: int| 520 <= i < 528 implies #[trigger] out@[i] == page_le_bytes(xcomp)[i
            - 520] by {}
        assert forall|i: int|
            0 <= i < 4096 && !(24 <= i < 28) && !(160 <= i < 416) && i != 512 && !(520 <= i
                < 528) implies #[trigger] out@[i] == src@[i] by {
            assert(out@[i] == xmms[i]);
        }
        assert forall|i: int| 24 <= i < 28 implies #[trigger] out@[i] == mxcsr_loaded(src@, i) by {
            assert(out@[i] == xmms[i]);
        }
        assert forall|i: int| 160 <= i < 416 implies #[trigger] out@[i] == le_bytes(
            reg_value(regs, xmm(((i - 160) / 16) as nat)) as nat,
            16,
        )[(i - 160) % 16] by {
            assert(out@[i] == xmms[i]);
        }
        assert(out@[512] == src@[512] | 2);
        proofs::lemma_area_written(features, regs, src@, out@);
        reveal(xsave_state);
    }
    Ghost(out@.subrange(0, size as int))
}

/// The PKRU that the XSAVE area of the VP whose record is `rec` holds, where the VP's components
/// are `features` (`spec::pkru_of`): PKRU's state, the area's last component, if XSTATE_BV holds
/// it and it lies past the XSAVE header, as on every CPU, and 0, its initial configuration, if it
/// doesn't or the VP's CPUID table doesn't enable it.
pub fn pkru<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    features: u64,
    Ghost(vp): Ghost<Vp>,
) -> (r: u32)
    requires
        features_ok(vp.cpuid, features),
        rec.areas::<M>(),
    ensures
        r == pkru_of(features, area(*rec)),
{
    proof {
        lemma_features_ok(vp.cpuid, features);
        proofs::lemma_features_within(vp.cpuid);
    }
    if features & (1u64 << 9u64) == 0 {
        return 0;
    }
    let src: &XsaveArea = ptr_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow()),
    );
    if src[513] & 2 == 0 {
        return 0;
    }
    let r = M::cpuid(0xd, 9);
    proof {
        assert(0x2e7u64 & (1u64 << 9u64) != 0) by (bit_vector);
        proofs::lemma_component(9, r);
    }
    let size = r[0] as u64;
    let end = area_size::<B, M>(features);
    if size < 4 || size + 576 > end {
        return 0;
    }
    read_u32(src, (end - size) as usize)
}

/// Whether VP `vp`, whose components are `features`, can take XSAVE state `state` as its own:
/// XRSTORS would take it as an area of those components (hv-spec's `xsave_regs`).
pub fn takes(features: u64, state: &Page, Ghost(vp): Ghost<Vp>) -> (ok: bool)
    requires
        features_ok(vp.cpuid, features),
    ensures
        ok == xsave_regs(vp, state@) is Some,
{
    proof {
        lemma_features_ok(vp.cpuid, features);
        reveal(xsave_regs);
    }
    if read_u64(state, 520) != features | 0x8000_0000_0000_0000 || read_u64(state, 512) & !features
        != 0 || read_u32(state, 24) & 0xffff_0000 != 0 {
        return false;
    }
    let mut k: usize = 528;
    while k < 576
        invariant
            528 <= k <= 576,
            state@.len() == 4096,
            forall|j: int| 528 <= j < k ==> state@[j] == 0,
        decreases 576 - k,
    {
        let b = state[k];
        if b != 0 {
            proof {
                lemma_features_ok(vp.cpuid, features);
                reveal(xsave_regs);
                assert(state@[k as int] != 0);
            }
            return false;
        }
        k += 1;
    }
    true
}

/// Whether VP `vp`, whose components are `features` and which can take XSAVE state `state`, may
/// hold each register that the state gives: always, since an XMM register may hold any value, and
/// the rest of the state any that XRSTORS takes (`registers::valid`).
pub fn valid(features: u64, state: &Page, Ghost(vp): Ghost<Vp>) -> (ok: bool)
    requires
        features_ok(vp.cpuid, features),
        xsave_regs(vp, state@) is Some,
    ensures
        ({
            let regs = xsave_regs(vp, state@)->Some_0;
            ok == forall|n: RegId| #[trigger]
                regs.contains_key(n) ==> value_valid(vp.cpuid, n, regs[n])
        }),
{
    let _ = (features, state);
    proof {
        reveal(xsave_regs);
        reveal(hv_spec::abi::register_value_valid);
        let e = layout::features(vp.cpuid);
        let regs = xsave_regs(vp, state@)->Some_0;
        assert forall|n: RegId| #[trigger] regs.contains_key(n) implies value_valid(
            vp.cpuid,
            n,
            regs[n],
        ) by {
            if n != layout::XSAVE_REST {
                assert(xmm(0) <= n < xmm(16));
            }
        }
    }
    true
}

/// Sets the XSAVE state of VP `vp`, whose record is `rec` and whose components are `features`, to
/// `state`, which it can take, with registers that it may hold. Like `regs::set`, it leaves no CPU
/// whose translations under the VP's tag are current for it (`Record::last_cpu`).
pub fn set_state<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    features: u64,
    state: &Page,
    Ghost(vp): Ghost<Vp>,
)
    requires
        agrees(vp, features, *old(rec)),
        features_ok(vp.cpuid, features),
        old(rec).idle(M::caps()),
        old(rec).areas::<M>(),
        xsave_regs(vp, state@) is Some,
        ({
            let regs = xsave_regs(vp, state@)->Some_0;
            forall|n: RegId| #[trigger] regs.contains_key(n) ==> value_valid(vp.cpuid, n, regs[n])
        }),
    ensures
        final(rec).idle(M::caps()),
        final(rec).areas::<M>(),
        final(rec).limits == old(rec).limits,
        final(rec).apic == old(rec).apic,
        final(rec).side == old(rec).side,
        final(rec).block.guest().vp_tag == old(rec).block.guest().vp_tag,
        final(rec).last_cpu is None,
        ({
            let regs = xsave_regs(vp, state@)->Some_0;
            &&& agrees(Vp { regs: vp.regs.union_prefer_right(regs), ..vp }, features, *final(rec))
            &&& !regs.contains_key(name::TSC_DEADLINE.0 as nat)
        }),
        table_ok(vp.cpuid, *old(rec)) ==> table_ok(vp.cpuid, *final(rec)),
        final(rec).table() == old(rec).table(),
        xstate_ok(*old(rec)) && old(rec).limits.features == features ==> xstate_ok(*final(rec)),
{
    proof {
        lemma_features_ok(vp.cpuid, features);
        proofs::lemma_features_within(vp.cpuid);
        proofs::lemma_area_end_grows(features, 2, 576);
        lemma_agrees(vp, features, *rec);
        reveal(xsave_regs);
    }
    let size = area_size::<B, M>(features) as usize;
    let ghost before = *rec;
    let ghost old_area = area(*rec);
    let bytes: &mut XsaveArea = ptr_mut_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow_mut()),
    );
    let mut k: usize = 0;
    while k < size
        invariant
            k <= size <= 4096,
            bytes@.len() == 4096,
            old_area.len() == 4096,
            state@.len() == 4096,
            forall|j: int| 0 <= j < k ==> #[trigger] bytes@[j] == state@[j],
            forall|j: int| k <= j < 4096 ==> #[trigger] bytes@[j] == old_area[j],
        decreases size - k,
    {
        bytes[k] = state[k];
        k += 1;
    }
    let ghost written = bytes@;
    rec.last_cpu = None;
    proof {
        let e = features;
        let regs = xsave_regs(vp, state@)->Some_0;
        let vp2 = Vp { regs: vp.regs.union_prefer_right(regs), ..vp };
        let after = area(*rec);
        assert(after == written);
        lemma_le_u64_frame(after, state@, 512);
        assert forall|n: nat| #[trigger]
            known_register(n) && n != TSC && !(rec.apic && n == name::TSC_DEADLINE.0) implies value(
            *rec,
            n,
        ) == reg_value(vp2.regs, n) by {
            lemma_loc(n);
            match loc(n) {
                Loc::Xmm(x) => {
                    let o = 160 + 16 * x as int;
                    lemma_le_u128_frame(after, state@, o);
                    assert(regs.contains_key(n));
                },
                _ => {
                    assert(value(*rec, n) == value(before, n));
                    assert(!regs.contains_key(n));
                },
            }
        }
        assert(layout::rest(e, after) == layout::rest(e, state@)) by {
            assert forall|j: int| 24 <= j < 28 implies #[trigger] mxcsr_loaded(after, j)
                == mxcsr_loaded(state@, j) by {}
            proofs::lemma_rest_kept(e, after, state@);
        }
        lemma_agrees(vp2, features, *rec);
        lemma_loc(name::TSC_DEADLINE.0 as nat);
        assert(!regs.contains_key(name::TSC_DEADLINE.0 as nat));
        if table_ok(vp.cpuid, before) {
            lemma_table_kept(vp.cpuid, before, *rec);
        }
        if xstate_ok(before) && before.limits.features == features {
            lemma_features_ok(vp.cpuid, features);
            proofs::lemma_features_within(vp.cpuid);
            proofs::lemma_mxcsr_high(state@);
            proofs::lemma_valid_kept(features, state@, after);
        }
    }
}

/// The index of the entry among the CPUID table `table`'s first `n` with `e`'s key, if any.
fn find_key(table: &CpuidTable, n: usize, e: CpuidEntry) -> (r: Option<usize>)
    requires
        n <= CPUID_ENTRIES,
    ensures
        r matches Some(j) ==> j < n && table@[j as int]@.0 == e@.0,
        r is None ==> forall|j: int| 0 <= j < n ==> #[trigger] table@[j]@.0 != e@.0,
{
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n <= CPUID_ENTRIES,
            forall|i: int| 0 <= i < j ==> #[trigger] table@[i]@.0 != e@.0,
        decreases n - j,
    {
        let t = table[j];
        if t.leaf == e.leaf && t.significant == e.significant && (!e.significant || t.subleaf
            == e.subleaf) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// Zeros bytes `from` to `to` of XSAVE area `area`, and leaves the others.
fn zero(area: &mut XsaveArea, from: usize, to: usize)
    requires
        from <= to <= 4096,
    ensures
        forall|i: int| from <= i < to ==> #[trigger] final(area)@[i] == 0,
        forall|i: int|
            0 <= i < 4096 && !(from <= i < to) ==> #[trigger] final(area)@[i] == old(area)@[i],
{
    let ghost before = area@;
    let mut j = from;
    while j < to
        invariant
            from <= j <= to <= 4096,
            area@.len() == 4096,
            forall|i: int| from <= i < j ==> #[trigger] area@[i] == 0,
            forall|i: int| 0 <= i < 4096 && !(from <= i < j) ==> #[trigger] area@[i] == before[i],
        decreases to - j,
    {
        area[j] = 0;
        j += 1;
    }
}

/// Resets XSAVE area `area` for components `e` (`spec::reset_bytes`), but for the XMM registers,
/// which keep their values, as a SetVpCpuid that changes the components does (hv-spec's
/// `cpuid_reset_regs`): their bytes stay if XSTATE_BV holds SSE's state, which it then does, and
/// are zeros, SSE's initial configuration, otherwise.
pub fn reset_keeping_xmms(area: &mut XsaveArea, e: u64)
    ensures
        forall|k: int|
            0 <= k < 16 ==> #[trigger] xmm_bits(final(area)@, k) == xmm_bits(old(area)@, k),
        26 <= layout::area_size(e) <= 4096 ==> layout::rest(e, final(area)@) == reset_value(
            layout::XSAVE_REST,
        ),
        e & 3 == 3 && layout::area_size(e) <= 4096 ==> layout::area_valid(e, final(area)@),
{
    let ghost before = area@;
    let keep = area[512] & 2 != 0;
    zero(area, 0, 160);
    zero(area, 416, 4096);
    if !keep {
        zero(area, 160, 416);
    }
    proof {
        assert forall|i: int| 0 <= i < 4096 implies #[trigger] area@[i] == if keep && 160 <= i
            < 416 {
            before[i]
        } else {
            0
        } by {}
    }
    area[24] = 0x80;
    area[25] = 0x1f;
    area[512] = 2;
    let ghost mid = area@;
    write_u64(area, 520, e | 0x8000_0000_0000_0000);
    proof {
        let after = area@;
        assert forall|i: int| 0 <= i < 4096 && !(520 <= i < 528) implies #[trigger] after[i]
            == mid[i] by {}
        lemma_sse_bit(before, 512);
        lemma_sse_bit(after, 512);
        assert(2u8 & 2 != 0) by (bit_vector);
        assert forall|k: int| 0 <= k < 16 implies #[trigger] xmm_bits(after, k) == xmm_bits(
            before,
            k,
        ) by {
            let o = 160 + 16 * k;
            if keep {
                lemma_le_u128_frame(after, before, o);
            } else {
                lemma_zero_u128(after, o);
            }
        }
        let r = Seq::new(
            4096,
            |i: int|
                if 160 <= i < 416 {
                    0u8
                } else {
                    after[i]
                },
        );
        lemma_le_u64_frame(r, after, 520);
        lemma_le_u64_frame(r, after, 512);
        assert(reset_bytes(e, r));
        if 26 <= layout::area_size(e) <= 4096 {
            proofs::lemma_reset_rest_any(e, r);
            assert forall|j: int| 24 <= j < 28 implies #[trigger] mxcsr_loaded(after, j)
                == mxcsr_loaded(r, j) by {}
            proofs::lemma_rest_kept(e, after, r);
        }
        if e & 3 == 3 && layout::area_size(e) <= 4096 {
            proofs::lemma_reset_valid(e, r);
            assert(after[26] == mid[26] && after[27] == mid[27]);
            proofs::lemma_valid_kept(e, r, after);
        }
    }
}

/// Merges `entries` into the CPUID table of VP `vp`, whose record is `rec` and whose components are
/// `features`, and resets the registers whose layout the change sets (hv-spec's
/// `cpuid_reset_regs`): if the components change, the XSAVE area but its XMM registers, and XCR0.
/// A later entry for a key replaces an earlier one. It returns the new table's limits, or nothing,
/// changing nothing, if the table can't hold the new keys, or if the new components' area wouldn't
/// fit the area's page, which no CPU's does (`table_limits`).
pub fn set_cpuid<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    features: u64,
    entries: &[CpuidEntry],
    Ghost(vp): Ghost<Vp>,
) -> (r: Option<Limits>)
    requires
        agrees(vp, features, *old(rec)),
        features_ok(vp.cpuid, features),
        table_ok(vp.cpuid, *old(rec)),
        old(rec).idle(M::caps()),
        old(rec).areas::<M>(),
        forall|k: CpuidKey| #[trigger]
            cpuid_of(entries@).contains_key(k) ==> cpuid_allowed(k, cpuid_of(entries@)[k]),
    ensures
        final(rec).idle(M::caps()),
        final(rec).areas::<M>(),
        final(rec).limits == old(rec).limits,
        final(rec).apic == old(rec).apic,
        final(rec).side == old(rec).side,
        final(rec).block.guest().vp_tag == old(rec).block.guest().vp_tag,
        match r {
            Some(l) => {
                let cpuid = vp.cpuid.union_prefer_right(cpuid_of(entries@));
                let regs = vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid));
                let new = Record { limits: l, ..*final(rec) };
                let kept = old(rec).limits.features == features;
                &&& limits_ok(cpuid, l)
                &&& table_ok(cpuid, *final(rec))
                &&& limits_ok(final(rec).table(), l)
                &&& agrees(Vp { cpuid, regs, ..vp }, l.features, *final(rec))
                &&& xstate_ok(*old(rec)) && kept ==> xstate_ok(new)
                &&& features_hosted(*old(rec)) && kept ==> features_hosted(new)
            },
            None => *final(rec) == *old(rec),
        },
{
    let ghost cpuid = vp.cpuid.union_prefer_right(cpuid_of(entries@));
    let ghost before = *rec;
    proof {
        lemma_table_ok(vp.cpuid, *rec);
        lemma_features_ok(vp.cpuid, features);
        lemma_agrees(vp, features, *rec);
    }
    let table: &CpuidTable = ptr_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow()),
    );
    let mut merged: CpuidTable = *table;
    let mut n = rec.cpuid_len as usize;
    let mut k: usize = 0;
    proof {
        assert(entries@.take(0) =~= Seq::<CpuidEntry>::empty());
        assert(vp.cpuid.union_prefer_right(Map::empty()) =~= vp.cpuid);
    }
    while k < entries.len()
        invariant
            k <= entries@.len(),
            n <= CPUID_ENTRIES,
            *rec == before,
            before == *old(rec),
            before.idle(M::caps()),
            before.areas::<M>(),
            merged@.len() == CPUID_ENTRIES,
            keys_distinct(merged@.take(n as int)),
            cpuid_of(merged@.take(n as int)) == vp.cpuid.union_prefer_right(
                cpuid_of(entries@.take(k as int)),
            ),
        decreases entries@.len() - k,
    {
        let e = entries[k];
        let ghost s = merged@.take(n as int);
        let ghost m = cpuid_of(entries@.take(k as int));
        proof {
            assert(entries@.take(k as int + 1) =~= entries@.take(k as int).push(e));
            proofs::lemma_cpuid_of_push(entries@.take(k as int), e);
            assert(vp.cpuid.union_prefer_right(m.insert(e@.0, e@.1))
                =~= vp.cpuid.union_prefer_right(m).insert(e@.0, e@.1));
        }
        match find_key(&merged, n, e) {
            Some(j) => {
                proof {
                    assert(s[j as int] == merged@[j as int]);
                    proofs::lemma_cpuid_of_update(s, j as int, e);
                }
                merged[j] = e;
                proof {
                    assert(merged@.take(n as int) =~= s.update(j as int, e));
                }
            },
            None => {
                if n == CPUID_ENTRIES {
                    return None;
                }
                proof {
                    proofs::lemma_cpuid_of_push(s, e);
                }
                merged[n] = e;
                proof {
                    let t = merged@.take(n as int + 1);
                    assert(t =~= s.push(e));
                    assert forall|a: int, b: int|
                        #![trigger t[a], t[b]]
                        0 <= a < b < t.len() implies t[a]@.0 != t[b]@.0 by {
                        if b == n {
                            assert(t[a] == merged@[a]);
                        } else {
                            assert(t[a] == s[a] && t[b] == s[b]);
                        }
                    }
                }
                n += 1;
            },
        }
        k += 1;
    }
    proof {
        assert(entries@.take(entries@.len() as int) =~= entries@);
    }
    let limits = table_limits::<B, M>(&merged, n)?;
    let dst: &mut CpuidTable = ptr_mut_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow_mut()),
    );
    *dst = merged;
    rec.cpuid_len = n as u32;
    let changed = limits.features != features;
    if changed {
        let xs: &mut XsaveArea = ptr_mut_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow_mut()),
        );
        reset_keeping_xmms(xs, limits.features);
        // XCR0 may enable only the table's components: x87 alone is valid under every table.
        rec.xcr0 = 1;
    }
    proof {
        lemma_table_ok(cpuid, *rec);
        lemma_limits_ok(cpuid, limits);
        reveal(cpuid_reset_regs);
        let regs = vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid));
        let vp2 = Vp { cpuid, regs, ..vp };
        if changed {
            proofs::lemma_area_end_grows(limits.features, 2, 576);
            assert forall|n: nat| #[trigger]
                known_register(n) && n != TSC && !(rec.apic && n
                    == name::TSC_DEADLINE.0) implies value(*rec, n) == reg_value(regs, n) by {
                lemma_loc(n);
                assert(value(before, n) == reg_value(vp.regs, n));
            }
        } else {
            assert(regs =~= vp.regs);
            assert forall|n: nat| #[trigger]
                known_register(n) && n != TSC && !(rec.apic && n
                    == name::TSC_DEADLINE.0) implies value(*rec, n) == reg_value(regs, n) by {
                assert(value(before, n) == reg_value(vp.regs, n));
            }
        }
        lemma_agrees(vp2, limits.features, *rec);
        proofs::lemma_features_within(cpuid);
        if changed {
            let e = limits.features;
            assert(1u64 & !e == 0 && 1u64 & 1 != 0 && 1u64 & 4 == 0 && 1u64 & 0xe0 == 0)
                by (bit_vector)
                requires
                    e & 3 == 3,
            ;
            proofs::lemma_xcr0_ok(1, e);
        }
        if features_hosted(before) && before.limits.features == features {
            lemma_features_ok(vp.cpuid, features);
            proofs::lemma_hosted_merged(vp.cpuid, cpuid_of(entries@));
        }
    }
    Some(limits)
}

/// What the CPUID table `table`'s first `len` entries let a VP's registers hold
/// (`policy::spec::limits_ok`): its XSAVE components (`table_features`), and the features,
/// address widths, and bits that `registers::valid` reads. Nothing if the components' compacted
/// area wouldn't fit the area's page, which no CPU's does: world-switch refuses to run children on
/// one whose children's components don't fit a frame.
fn table_limits<B: ControlBlock, M: Blocks<B>>(table: &CpuidTable, len: usize) -> (r: Option<
    Limits,
>)
    requires
        len <= CPUID_ENTRIES,
    ensures
        match r {
            Some(l) => limits_ok(cpuid_of(table@.take(len as int)), l),
            None => layout::area_size(layout::features(cpuid_of(table@.take(len as int)))) > 4096,
        },
{
    let ghost t = cpuid_of(table@.take(len as int));
    let features = table_features(table, len);
    proof {
        proofs::lemma_features_within(t);
    }
    if area_size::<B, M>(features) > 4096 {
        return None;
    }
    let basic = table_result_of(table, len, 1, 0);
    let seven = table_result_of(table, len, 7, 0);
    let seven_one = table_result_of(table, len, 7, 1);
    let extended = table_result_of(table, len, 0x8000_0001, 0);
    let widths = table_result_of(table, len, 0x8000_0008, 0)[0];
    let cr4 = 0x7ff | gate(bit_set(seven[2], 2), 0x800) | gate(bit_set(seven[2], 16), 0x1000)
        | gate(bit_set(seven[1], 0), 0x1_0000) | gate(bit_set(basic[2], 17), 0x2_0000) | gate(
        bit_set(basic[2], 26),
        0x4_0000,
    ) | gate(bit_set(seven[1], 7), 0x10_0000) | gate(bit_set(seven[1], 20), 0x20_0000) | gate(
        bit_set(seven[2], 3),
        0x40_0000,
    ) | gate(bit_set(seven_one[0], 6), 0x800_0000) | gate(bit_set(seven_one[0], 26), 0x1000_0000);
    let efer = gate(bit_set(extended[3], 11), 0x1) | gate(bit_set(extended[3], 29), 0x500) | gate(
        bit_set(extended[3], 20),
        0x800,
    );
    proof {
        proofs::lemma_field_bytes(widths);
    }
    let (linear, physical) = ((widths >> 8u32) as u8, widths as u8);
    let l = Limits {
        features,
        cr4,
        efer,
        linear: if linear == 0 {
            48
        } else {
            linear
        },
        physical: if physical == 0 {
            36
        } else {
            physical
        },
        lam: bit_set(seven_one[0], 26),
        mtrr: bit_set(basic[3], 12),
        tsc_aux: bit_set(extended[3], 27) || bit_set(seven[2], 22),
    };
    proof {
        lemma_limits_ok(t, l);
    }
    Some(l)
}

/// The index of the last of `entries` for `leaf` and `subleaf` if `exact`, or else for `leaf` and
/// every subleaf (`spec::key_of`), as `last_key` finds it in a table.
fn last_entry(entries: &[CpuidEntry], leaf: u32, subleaf: u32, exact: bool) -> (r: Option<usize>)
    ensures
        match r {
            Some(k) => {
                &&& k < entries@.len()
                &&& entries@[k as int]@.0 == key_of(leaf as nat, subleaf as nat, exact)
                &&& forall|j: int|
                    k < j < entries@.len() ==> #[trigger] entries@[j]@.0 != key_of(
                        leaf as nat,
                        subleaf as nat,
                        exact,
                    )
            },
            None => forall|j: int|
                0 <= j < entries@.len() ==> #[trigger] entries@[j]@.0 != key_of(
                    leaf as nat,
                    subleaf as nat,
                    exact,
                ),
        },
{
    let mut k = entries.len();
    while k > 0
        invariant
            k <= entries@.len(),
            forall|j: int|
                k <= j < entries@.len() ==> #[trigger] entries@[j]@.0 != key_of(
                    leaf as nat,
                    subleaf as nat,
                    exact,
                ),
        decreases k,
    {
        k -= 1;
        let t = entries[k];
        if t.leaf == leaf && t.significant == exact && (!exact || t.subleaf == subleaf) {
            return Some(k);
        }
    }
    None
}

/// The results for `leaf`'s entry for `subleaf` if `exact`, or else for every subleaf, that the
/// CPUID table `table`'s first `len` entries give once `entries` are merged into them: the last of
/// `entries` for the key, or else the table's, if either has one.
fn merged_key(
    table: &CpuidTable,
    len: usize,
    entries: &[CpuidEntry],
    leaf: u32,
    subleaf: u32,
    exact: bool,
) -> (r: Option<[u32; 4]>)
    requires
        len <= CPUID_ENTRIES,
    ensures
        ({
            let m = cpuid_of(table@.take(len as int) + entries@);
            let key = key_of(leaf as nat, subleaf as nat, exact);
            match r {
                Some(x) => m.contains_key(key) && m[key] == (
                    x[0] as nat,
                    x[1] as nat,
                    x[2] as nat,
                    x[3] as nat,
                ),
                None => !m.contains_key(key),
            }
        }),
{
    let ghost s = table@.take(len as int) + entries@;
    let ghost key = key_of(leaf as nat, subleaf as nat, exact);
    if let Some(k) = last_entry(entries, leaf, subleaf, exact) {
        proof {
            assert(s[len + k] == entries@[k as int]);
            assert forall|j: int| len + k < j < s.len() implies #[trigger] s[j]@.0 != key by {
                assert(s[j] == entries@[j - len]);
            }
            proofs::lemma_cpuid_of_last(s, len + k);
        }
        return Some(entries[k].result);
    }
    match last_key(table, len, leaf, subleaf, exact) {
        Some(k) => {
            proof {
                assert(s[k as int] == table@[k as int]);
                assert forall|j: int| k < j < s.len() implies #[trigger] s[j]@.0 != key by {
                    if j < len {
                        assert(s[j] == table@[j]);
                    } else {
                        assert(s[j] == entries@[j - len]);
                    }
                }
                proofs::lemma_cpuid_of_last(s, k as int);
            }
            Some(table[k].result)
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j]@.0 != key by {
                    if j < len {
                        assert(s[j] == table@[j]);
                    } else {
                        assert(s[j] == entries@[j - len]);
                    }
                }
                proofs::lemma_cpuid_of_absent(s, key);
            }
            None
        },
    }
}

/// What the CPUID table `table`'s first `len` entries give for `leaf` and `subleaf` once `entries`
/// are merged into them (hv-spec's `xsave::table_result`).
fn merged_result(
    table: &CpuidTable,
    len: usize,
    entries: &[CpuidEntry],
    leaf: u32,
    subleaf: u32,
) -> (r: [u32; 4])
    requires
        len <= CPUID_ENTRIES,
    ensures
        layout::table_result(
            cpuid_of(table@.take(len as int) + entries@),
            leaf as nat,
            subleaf as nat,
        ) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
{
    if let Some(r) = merged_key(table, len, entries, leaf, subleaf, true) {
        return r;
    }
    if let Some(r) = merged_key(table, len, entries, leaf, subleaf, false) {
        return r;
    }
    [0u32, 0, 0, 0]
}

/// Whether VP `vp`, whose record is `rec`, keeps its PKRU once `entries` are merged into its CPUID
/// table (hv-spec's `pkru_saved`): the merged table reports protection keys
/// (CPUID.(07H,0):ECX.PKU) only with XSAVE's PKRU component, component 9, which the world switch
/// then saves.
pub fn keeps_pkru<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    entries: &[CpuidEntry],
    Ghost(vp): Ghost<Vp>,
) -> (r: bool)
    requires
        table_ok(vp.cpuid, *rec),
        rec.areas::<M>(),
    ensures
        r == pkru_saved(vp.cpuid.union_prefer_right(cpuid_of(entries@))),
{
    proof {
        lemma_table_ok(vp.cpuid, *rec);
    }
    let table: &CpuidTable = ptr_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow()),
    );
    let len = rec.cpuid_len as usize;
    proof {
        proofs::lemma_cpuid_of_append(table@.take(len as int), entries@);
    }
    let seven = merged_result(table, len, entries, 7, 0);
    let components = (3 | merged_result(table, len, entries, 0xd, 0)[0] as u64) & CHILD_XSTATE;
    proof {
        assert(components & (1u64 << 9u64) == components & 0x200) by (bit_vector);
    }
    !bit_set(seven[2], 3) || components & 0x200 != 0
}

} // verus!
