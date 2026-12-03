// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child VP's XSAVE state: the area in its record, in the compacted format of the components
//! that its CPUID table enables, and the table's entries.

use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_ref, ptr_ref};

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
#[cfg(verus_only)]
use hv_partition::partition::vp::spec::regs_of;
#[cfg(verus_only)]
use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{xsave_regs, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::encode::xsave_state;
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
use super::regs::spec::agrees;
use crate::directory::Records;
use crate::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
#[cfg(verus_only)]
use spec::{features_ok, reset_bytes};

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

/// The XSAVE components that the CPUID table `table`'s first `len` entries enable (hv-spec's
/// `xsave::features`): x87 and SSE, and those of leaf 0Dh, subleaf 0, EAX, that a child may
/// enable.
#[verifier::external_body]
fn table_features(table: &CpuidTable, len: usize) -> u64 {
    let mut eax: u64 = 0;
    let mut k: usize = 0;
    while k < len {
        let e = table[k];
        if e.leaf == 0xd && (!e.significant || e.subleaf == 0) {
            eax = e.result[0] as u64;
            if e.significant {
                break;
            }
        }
        k += 1;
    }
    (3 | eax) & crate::switch::CHILD_XSTATE
}

/// The size of a compacted XSAVE area with components `e` (hv-spec's `xsave::area_size`): the
/// legacy area and the XSAVE header, and then each component from 2 on in `e`, in order, with the
/// CPU's size for it, from an offset aligned to 64 bytes if the CPU says so (CPUID leaf 0Dh). A
/// child's components fit a page.
#[verifier::external_body]
fn area_size<B: ControlBlock, M: Blocks<B>>(e: u64) -> u64 {
    let mut end: u64 = 576;
    let mut c: u32 = 2;
    while c <= 9 {
        if e & (1 << c) != 0 {
            let r = M::cpuid(0xd, c);
            if r[2] & 2 != 0 {
                end = (end + 63) & !63;
            }
            end += r[0] as u64;
        }
        c += 1;
    }
    if end > 4096 {
        super::stop();
    }
    end
}

/// The size, in bytes, of the XSAVE state of VP `vp`, whose components are `features`
/// (hv-spec's `xsave_size`). It fits a page.
#[verifier::external_body]
pub fn size<B: ControlBlock, M: Blocks<B>>(features: u64, Ghost(vp): Ghost<Vp>) -> (n: u64)
    requires
        features_ok(vp.cpuid, features),
    ensures
        n as nat == xsave_size(vp),
        n <= PAGE_SIZE,
{
    area_size::<B, M>(features)
}

/// Writes the XSAVE state of VP `vp`, whose record is `rec` and whose components are `features`,
/// with the registers `dirty`, by name and value, in place of its own, to the start of root page
/// `page`, by page number: hv-spec's `xsave_state`. It returns the bytes that it wrote.
///
/// # Safety
///
/// `page` is the root's RAM, which the partition table checks against its frame table.
#[verifier::external_body]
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
    let area: &XsaveArea = ptr_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow()),
    );
    let mut out = *area;
    // The XMM registers are in their initial configuration, zeros, if XSTATE_BV doesn't have
    // SSE's state; the state that hv-spec's `xsave::area` describes always has it.
    if out[512] & 2 == 0 {
        out[160..416].fill(0);
        out[512] |= 2;
    }
    let mut k: usize = 0;
    while k < dirty.len() {
        let (n, value) = dirty[k];
        if (name::XMM0.0..name::XMM0.0 + 16).contains(&n) {
            let off = 160 + 16 * (n - name::XMM0.0) as usize;
            out[off..off + 16].copy_from_slice(&value.to_le_bytes());
        }
        k += 1;
    }
    let size = area_size::<B, M>(features) as usize;
    // SAFETY: the caller vouches that `page` is the root's RAM.
    unsafe { M::write_root(page, &out[..size]) };
    Ghost::assume_new()
}

/// Whether VP `vp`, whose components are `features`, can take XSAVE state `state` as its own:
/// XRSTORS would take it as an area of those components (hv-spec's `xsave_regs`).
#[verifier::external_body]
pub fn takes(features: u64, state: &Page, Ghost(vp): Ghost<Vp>) -> (ok: bool)
    requires
        features_ok(vp.cpuid, features),
    ensures
        ok == xsave_regs(vp, state@) is Some,
{
    let mut header: u64 = 0;
    let mut k: usize = 528;
    while k < 576 {
        header |= state[k] as u64;
        k += 1;
    }
    let (xcomp, xstate) = (read_u64(state, 520), read_u64(state, 512));
    xcomp == features | 0x8000_0000_0000_0000 && xstate & !features == 0 && header == 0 && read_u32(
        state,
        24,
    ) & 0xffff_0000 == 0
}

/// Whether VP `vp`, whose components are `features` and which can take XSAVE state `state`, may
/// hold each register that the state gives.
#[verifier::external_body]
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
    // Every register value that an area that XRSTORS takes gives is valid (world-switch's
    // `register_value_valid`).
    let _ = (features, state);
    true
}

/// Sets the XSAVE state of VP `vp`, whose record is `rec` and whose components are `features`, to
/// `state`, which it can take, with registers that it may hold.
#[verifier::external_body]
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
    let size = area_size::<B, M>(features) as usize;
    let area: &mut XsaveArea = ptr_mut_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow_mut()),
    );
    area[..size].copy_from_slice(&state[..size]);
    rec.last_cpu = None;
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
