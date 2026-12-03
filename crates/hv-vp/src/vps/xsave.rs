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
use hv_spec::abi::reg_value;
#[cfg(verus_only)]
use hv_spec::abi::xsave as layout;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::cpuid_reset_regs;
#[cfg(verus_only)]
use hv_spec::prim::RegId;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
use super::policy::Limits;
#[cfg(verus_only)]
use super::policy::spec::limits_ok;
#[cfg(verus_only)]
use super::policy::value_valid;
#[cfg(verus_only)]
use super::regs::Loc;
#[cfg(verus_only)]
use super::regs::proofs::{lemma_le_u64_frame, lemma_le_u128_frame, lemma_loc};
#[cfg(verus_only)]
use super::regs::spec::{agrees, area, lemma_agrees, loc, value, xmm_bits};
use crate::directory::Records;
use crate::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
use crate::switch::CHILD_XSTATE;
#[cfg(verus_only)]
use spec::{features_ok, key_0d, lemma_features_ok, pkru_of, reset_bytes};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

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

/// The index of the last of the CPUID table `table`'s first `len` entries for leaf 0Dh and subleaf
/// 0 if `exact`, or else for leaf 0Dh and every subleaf (`spec::key_0d`).
fn last_0d(table: &CpuidTable, len: usize, exact: bool) -> (r: Option<usize>)
    requires
        len <= CPUID_ENTRIES,
    ensures
        match r {
            Some(k) => {
                &&& k < len
                &&& table@[k as int]@.0 == key_0d(exact)
                &&& forall|j: int| k < j < len ==> #[trigger] table@[j]@.0 != key_0d(exact)
            },
            None => forall|j: int| 0 <= j < len ==> #[trigger] table@[j]@.0 != key_0d(exact),
        },
{
    let mut k = len;
    while k > 0
        invariant
            k <= len <= CPUID_ENTRIES,
            forall|j: int| k <= j < len ==> #[trigger] table@[j]@.0 != key_0d(exact),
        decreases k,
    {
        k -= 1;
        let t = table[k];
        if t.leaf == 0xd && t.significant == exact && (!exact || t.subleaf == 0) {
            return Some(k);
        }
    }
    None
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
    let ghost s = table@.take(len as int);
    let ghost (exact, any) = (key_0d(true), key_0d(false));
    proof {
        assert forall|j: int| 0 <= j < len implies #[trigger] s[j] == table@[j] by {}
    }
    let eax: u64 = match last_0d(table, len, true) {
        Some(k) => {
            proof {
                assert forall|j: int| k < j < s.len() implies #[trigger] s[j]@.0
                    != s[k as int]@.0 by {
                    assert(table@[j]@.0 != exact);
                }
                proofs::lemma_cpuid_of_last(s, k as int);
            }
            table[k].result[0] as u64
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j]@.0 != exact by {
                    assert(table@[j]@.0 != exact);
                }
                proofs::lemma_cpuid_of_absent(s, exact);
            }
            match last_0d(table, len, false) {
                Some(k) => {
                    proof {
                        assert forall|j: int| k < j < s.len() implies #[trigger] s[j]@.0
                            != s[k as int]@.0 by {
                            assert(table@[j]@.0 != any);
                        }
                        proofs::lemma_cpuid_of_last(s, k as int);
                    }
                    table[k].result[0] as u64
                },
                None => {
                    proof {
                        assert forall|j: int| 0 <= j < s.len() implies #[trigger] s[j]@.0
                            != any by {
                            assert(table@[j]@.0 != any);
                        }
                        proofs::lemma_cpuid_of_absent(s, any);
                    }
                    0
                },
            }
        },
    };
    (3 | eax) & CHILD_XSTATE
}

/// The size of a compacted XSAVE area with components `e`, which a child may enable (hv-spec's
/// `xsave::area_size`): the legacy area and the XSAVE header, and then each component from 2 on
/// in `e`, in order, with the CPU's size for it, from an offset aligned to 64 bytes if the CPU says
/// so (CPUID leaf 0Dh).
fn area_size<B: ControlBlock, M: Blocks<B>>(e: u64) -> (n: u64)
    requires
        e & !CHILD_XSTATE == 0,
        layout::area_size(e) <= 4096,
    ensures
        n == layout::area_size(e),
{
    let mut end: u64 = 576;
    let mut c: u64 = 2;
    proof {
        proofs::lemma_area_end_grows(e, 2, 576);
    }
    while c <= 9
        invariant
            2 <= c <= 10,
            e & !CHILD_XSTATE == 0,
            layout::area_end(e, c as nat, end as nat) == layout::area_size(e),
            layout::area_size(e) <= 4096,
            end <= 4096,
        decreases 10 - c,
    {
        let ghost before = end;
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
            end = end + r[0] as u64;
            proof {
                proofs::lemma_area_end_grows(e, (c + 1) as nat, end as nat);
            }
        }
        c += 1;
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
/// with each XMM register's value, SSE's state in XSTATE_BV, and XCOMP_BV for `features`.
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
            0 <= i < 4096 && !(160 <= i < 416) && i != 512 && !(520 <= i
                < 528) implies #[trigger] out@[i] == src@[i] by {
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
/// it, and 0, its initial configuration, if it doesn't or the VP's CPUID table doesn't enable it.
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
    if size < 4 || size > end {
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
/// `state`, which it can take, with registers that it may hold.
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
        ({
            let regs = xsave_regs(vp, state@)->Some_0;
            agrees(Vp { regs: vp.regs.union_prefer_right(regs), ..vp }, features, *final(rec))
        }),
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
        assert forall|n: nat| #[trigger] known_register(n) && n != TSC implies value(*rec, n)
            == reg_value(vp2.regs, n) by {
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
            assert(Seq::new(
                layout::area_size(e),
                |j: int|
                    if layout::xmm_byte(j) || layout::xcomp_byte(j) {
                        0
                    } else if j == 512 {
                        after[j] & 0xfd
                    } else {
                        after[j]
                    },
            ) =~= Seq::new(
                layout::area_size(e),
                |j: int|
                    if layout::xmm_byte(j) || layout::xcomp_byte(j) {
                        0
                    } else if j == 512 {
                        state@[j] & 0xfd
                    } else {
                        state@[j]
                    },
            ));
        }
        lemma_agrees(vp2, features, *rec);
    }
}

/// Merges `entries`, whose keys are distinct, into the CPUID table of VP `vp`, whose record is
/// `rec` and whose components are `features`, and resets the registers whose layout the change
/// sets (hv-spec's `cpuid_reset_regs`): the XSAVE area, if the components change. It returns the
/// new table's limits, or nothing, changing nothing, if the table can't hold the new keys.
#[verifier::external_body]
pub fn set_cpuid<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    features: u64,
    entries: &[CpuidEntry],
    Ghost(vp): Ghost<Vp>,
) -> (r: Option<Limits>)
    requires
        agrees(vp, features, *old(rec)),
        features_ok(vp.cpuid, features),
        old(rec).idle(M::caps()),
        old(rec).areas::<M>(),
    ensures
        final(rec).idle(M::caps()),
        final(rec).areas::<M>(),
        match r {
            Some(l) => {
                let cpuid = vp.cpuid.union_prefer_right(cpuid_of(entries@));
                let regs = vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid));
                &&& limits_ok(cpuid, l)
                &&& agrees(Vp { cpuid, regs, ..vp }, l.features, *final(rec))
            },
            None => *final(rec) == *old(rec),
        },
{
    let _ = features;
    let table: &mut CpuidTable = ptr_mut_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow_mut()),
    );
    let len = rec.cpuid_len as usize;
    let mut added: usize = 0;
    let mut k: usize = 0;
    while k < entries.len() {
        let mut j: usize = 0;
        let mut found = false;
        while j < len {
            let t = table[j];
            if t.leaf == entries[k].leaf && t.significant == entries[k].significant && t.subleaf
                == entries[k].subleaf {
                found = true;
            }
            j += 1;
        }
        if !found {
            added += 1;
        }
        k += 1;
    }
    if len + added > CPUID_ENTRIES {
        return None;
    }
    let before = table_features(table, len);
    let mut n = len;
    let mut k: usize = 0;
    while k < entries.len() {
        let mut j: usize = 0;
        let mut at = n;
        while j < n {
            let t = table[j];
            if t.leaf == entries[k].leaf && t.significant == entries[k].significant && t.subleaf
                == entries[k].subleaf {
                at = j;
            }
            j += 1;
        }
        table[at] = entries[k];
        if at == n {
            n += 1;
        }
        k += 1;
    }
    let after = table_features(table, n);
    let limits = table_limits(table, n);
    rec.cpuid_len = n as u32;
    if after != before {
        let area: &mut XsaveArea = ptr_mut_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow_mut()),
        );
        *area = reset_area(after);
        // XCR0 may enable only the table's components: x87 alone is valid under every table.
        rec.xcr0 = 1;
    }
    Some(limits)
}

/// What the CPUID table `table`'s first `len` entries let a VP's registers hold
/// (`policy::spec::limits_ok`): its XSAVE components (`table_features`), and the features,
/// address widths, and bits that `registers::valid` reads.
#[verifier::external_body]
fn table_limits(table: &CpuidTable, len: usize) -> Limits {
    let result = |leaf: u32, subleaf: u32| -> [u32; 4]
        {
            let mut any = [0u32;4];
            let mut k: usize = 0;
            while k < len {
                let e = table[k];
                if e.leaf == leaf && e.significant && e.subleaf == subleaf {
                    return e.result;
                } else if e.leaf == leaf && !e.significant {
                    any = e.result;
                }
                k += 1;
            }
            any
        };
    let gate = |on: bool, bits: u64|
        if on {
            bits
        } else {
            0
        };
    let (basic, seven, seven_one) = (result(1, 0), result(7, 0), result(7, 1));
    let (extended, widths) = (result(0x8000_0001, 0), result(0x8000_0008, 0)[0]);
    let cr4 = 0x7ff | gate(seven[2] & 0x4 != 0, 0x800) | gate(seven[2] & 0x1_0000 != 0, 0x1000)
        | gate(seven[1] & 0x1 != 0, 0x1_0000) | gate(basic[2] & 0x2_0000 != 0, 0x2_0000) | gate(
        basic[2] & 0x400_0000 != 0,
        0x4_0000,
    ) | gate(seven[1] & 0x80 != 0, 0x10_0000) | gate(seven[1] & 0x10_0000 != 0, 0x20_0000) | gate(
        seven[2] & 0x8 != 0,
        0x40_0000,
    ) | gate(seven_one[0] & 0x40 != 0, 0x800_0000) | gate(
        seven_one[0] & 0x400_0000 != 0,
        0x1000_0000,
    );
    let efer = gate(extended[3] & 0x800 != 0, 0x1) | gate(extended[3] & 0x2000_0000 != 0, 0x500)
        | gate(extended[3] & 0x10_0000 != 0, 0x800);
    let (linear, physical) = ((widths >> 8) as u8, widths as u8);
    Limits {
        features: table_features(table, len),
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
        lam: seven_one[0] & 0x400_0000 != 0,
        mtrr: basic[3] & 0x1000 != 0,
        tsc_aux: extended[3] & 0x800_0000 != 0 || seven[2] & 0x40_0000 != 0,
    }
}

} // verus!
