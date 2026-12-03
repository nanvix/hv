// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state: the area in its record, in the compacted format of the components
//! that its CPUID table enables, and the table's entries. So far, a new VP's area in its reset
//! state, the components that a table enables (`spec::features_ok`), the area's size, and
//! SET_VP_STATE: the checks of a state that it gives, and the state's bytes in the area.

use vstd::prelude::*;
use vstd::raw_ptr::ptr_mut_ref;

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xmm, xsave_regs, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::reg_value;
#[cfg(verus_only)]
use hv_spec::abi::xsave as layout;
#[cfg(verus_only)]
use hv_spec::prim::RegId;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
#[cfg(verus_only)]
use super::policy::value_valid;
#[cfg(verus_only)]
use super::regs::Loc;
#[cfg(verus_only)]
use super::regs::proofs::{lemma_le_u64_frame, lemma_le_u128_frame, lemma_loc};
#[cfg(verus_only)]
use super::regs::spec::{agrees, area, lemma_agrees, loc, value};
use crate::directory::Records;
use crate::record::{Record, XsaveArea};
#[cfg(verus_only)]
use crate::switch::CHILD_XSTATE;
#[cfg(verus_only)]
use spec::{features_ok, lemma_features_ok, reset_bytes};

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

/// Sets the XSAVE state of VP `vp`, whose record is `rec` and whose components are `features`, to
/// `state`, which it can take, with registers that it may hold: the state's bytes, as far as the
/// area of the VP's components goes.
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

} // verus!
