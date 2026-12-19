// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's register page as hv writes it (docs/abi.md, "Page 1, registers"): TLFS
//! `HV_X64_REGISTER_PAGE`, version 1, valid, with no field dirty and each register as
//! GetVpRegisters reads it from the VP's record (`regs::read`), but CR8, which its writer gives
//! (`show`): a stage B VP's record doesn't hold it, since its APIC side holds the TPR, whose class
//! the VP's CR8 is. hv rewrites it when a call changes the VP's state and at every exit, so that the
//! VMM's copy of the registers stays current (hv-partition's `page::shows`).

use vstd::prelude::*;

use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_hypercall::page::spec::le_bytes;
use hv_hypercall::page::{Page, write_u64};
use hv_partition::partition::vp::page::{HEADER, WORDS, WRITTEN};
#[cfg(verus_only)]
use hv_partition::partition::vp::page::{page_word, shows, word};
#[cfg(verus_only)]
use hv_partition::ports::spec::{page_reads, stage_b};
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi::apic::derived;
#[cfg(verus_only)]
use hv_spec::abi::decode::le_u64;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::reg_value;
#[cfg(verus_only)]
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
use super::regs::read;
#[cfg(verus_only)]
use super::regs::spec::value;
#[cfg(verus_only)]
use crate::apic::regs::spec::tpr_class;
use crate::directory::Records;
use crate::record::Record;

verus! {

/// The values of the registers that the register page of the VP whose record is `rec` shows, with
/// `cr8` as its CR8, by name: the record's (`regs::spec::value`), but CR8, which is the record's
/// for a stage A VP, and the class of the TPR that a stage B VP's APIC side holds (hv-spec's
/// `abi::apic::derived`).
pub open spec fn shown<B: ControlBlock>(rec: Record<B>, cr8: u64) -> spec_fn(nat) -> int {
    |n: nat|
        if n == name::CR8.0 {
            cr8 as int
        } else {
            value(rec, n)
        }
}

/// The register `k`th after `first`, by name.
fn after(first: u32, k: usize) -> (n: u32)
    requires
        first as nat + k <= u32::MAX,
    ensures
        n == first + k,
{
    first + k as u32
}

/// Half `high` of the 128-bit value `v`: its high 64 bits if `high`, else its low ones.
fn half(v: u128, high: bool) -> (w: u64)
    ensures
        w == hv_partition::partition::vp::page::half(
            v as int,
            if high {
                1
            } else {
                0
            },
        ),
{
    if high {
        (v >> 64u128) as u64
    } else {
        v as u64
    }
}

/// Word `j` of the register page of the VP whose record is `rec`, with `cr8` as its CR8.
fn word_of<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, cr8: u64, j: usize) -> (w: u64)
    requires
        rec.areas::<M>(),
        j < WORDS,
    ensures
        w == page_word(shown(*rec, cr8), j as int),
{
    if j == 0 {
        HEADER
    } else if j <= 16 {
        read::<B, M>(rec, after(name::RAX.0, j - 1)) as u64
    } else if j == 17 {
        read::<B, M>(rec, name::RIP.0) as u64
    } else if j == 18 {
        read::<B, M>(rec, name::RFLAGS.0) as u64
    } else if j == 19 {
        0
    } else if j < 32 {
        half(read::<B, M>(rec, after(name::XMM0.0, (j - 20) / 2)), (j - 20) % 2 == 1)
    } else if j < 44 {
        half(read::<B, M>(rec, after(name::ES.0, (j - 32) / 2)), (j - 32) % 2 == 1)
    } else if j == 44 {
        read::<B, M>(rec, name::CR0.0) as u64
    } else if j == 45 {
        read::<B, M>(rec, name::CR3.0) as u64
    } else if j == 46 {
        read::<B, M>(rec, name::CR4.0) as u64
    } else if j == 47 {
        cr8
    } else if j == 48 {
        read::<B, M>(rec, name::EFER.0) as u64
    } else if j == 49 {
        read::<B, M>(rec, name::DR7.0) as u64
    } else if j == 50 {
        read::<B, M>(rec, name::PENDING_INTERRUPTION.0) as u64
    } else if j == 51 {
        read::<B, M>(rec, name::INTERRUPT_STATE.0) as u64
    } else {
        0
    }
}

/// Writing at bytes `off` to `off + 8` keeps word `k` of a page, which ends before them.
proof fn lemma_word_kept(before: Seq<u8>, after: Seq<u8>, off: int, v: u64, k: int)
    requires
        0 <= k,
        8 * k + 8 <= off,
        off + 8 <= before.len(),
        after == before.take(off) + le_bytes(v) + before.skip(off + 8),
    ensures
        word(after, k) == word(before, k),
{
    assert forall|b: int| 8 * k <= b < 8 * k + 8 implies #[trigger] after[b] == before[b] by {
        assert(after[b] == before.take(off)[b]);
    }
}

/// The register page of the VP whose record is `rec`, with `cr8` as its CR8, in `page`'s first
/// `WRITTEN` bytes: the bytes that `show` writes. It leaves the rest of `page` as it was.
pub fn encode<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, cr8: u64, page: &mut Page)
    requires
        rec.areas::<M>(),
    ensures
        forall|j: int|
            0 <= j < WORDS ==> #[trigger] word(final(page)@, j) == page_word(shown(*rec, cr8), j),
{
    let mut j: usize = 0;
    while j < WORDS
        invariant
            j <= WORDS,
            rec.areas::<M>(),
            forall|k: int|
                0 <= k < j ==> #[trigger] word(page@, k) == page_word(shown(*rec, cr8), k),
        decreases WORDS - j,
    {
        let w = word_of::<B, M>(rec, cr8, j);
        let ghost before = page@;
        write_u64(page, 8 * j, w);
        proof {
            assert forall|k: int| 0 <= k < j + 1 implies #[trigger] word(page@, k) == page_word(
                shown(*rec, cr8),
                k,
            ) by {
                if k < j {
                    lemma_word_kept(before, page@, 8 * j as int, w, k);
                }
            }
        }
        j += 1;
    }
}

/// Rewrites the register page of the VP whose record is `rec` from the record, with `cr8` as its
/// CR8 (`shown`), with no field dirty, and returns the bytes that it wrote there.
///
/// # Safety
///
/// The VP's run page is the root's RAM: CreateVp checked it, and the partition table keeps it the
/// root's while the VP exists (hv-partition's `Vps::in_run_page`).
pub unsafe fn show<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    cr8: u64,
) -> (r: Ghost<Seq<u8>>)
    requires
        rec.areas::<M>(),
    ensures
        shows(r@, shown(*rec, cr8)),
{
    let mut page: Page = [0u8;PAGE_SIZE];
    encode::<B, M>(rec, cr8, &mut page);
    let all: &[u8] = &page;
    let bytes = &all[..WRITTEN];
    // SAFETY: as the caller guarantees.
    unsafe { M::write_root(rec.run_page[1], bytes) };
    let ghost written = page@.take(WRITTEN as int);
    proof {
        assert forall|j: int| 0 <= j < WORDS implies #[trigger] word(written, j) == page_word(
            shown(*rec, cr8),
            j,
        ) by {
            assert forall|b: int| 8 * j <= b < 8 * j + 8 implies #[trigger] written[b]
                == page@[b] by {}
            assert(word(written, j) == word(page@, j));
        }
    }
    Ghost(written)
}

/// Rewrites the register page of the VP whose record is `rec` from the record, CR8 included, with
/// no field dirty, and returns the bytes that it wrote there (`show`).
///
/// # Safety
///
/// As for `show`.
pub unsafe fn rewrite<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(rec: &Record<B>) -> (r:
    Ghost<Seq<u8>>)
    requires
        rec.areas::<M>(),
    ensures
        shows(r@, shown(*rec, rec.cr8 as u64)),
{
    // SAFETY: as the caller guarantees.
    unsafe { show::<B, M>(rec, rec.cr8 as u64) }
}

/// The CR8 that GetVpRegisters reads of VP `vp`, which its register page shows (hv-partition's
/// `page_reads`): a stage B VP's TPR's class (`apic::regs::spec::tpr_class`), as hv-spec derives it
/// (`abi::apic::derived`), and another VP's CR8 as its view holds it.
pub proof fn lemma_page_cr8(vp: Vp)
    ensures
        page_reads(vp)(name::CR8.0 as nat) == if stage_b(vp) {
            tpr_class(vp.regs)
        } else {
            reg_value(vp.regs, name::CR8.0 as nat)
        },
{
    reveal(page_reads);
}

/// A page that shows the registers of record `rec`, with `cr8` as its CR8, shows those of a view
/// `vp` that the record holds as GetVpRegisters reads them (hv-partition's `page_reads`), if `cr8`
/// is the view's CR8 as GetVpRegisters reads it: the page's other registers are v0's, and none is
/// the TSC or IA32_TSC_DEADLINE, which a stage B VP's record doesn't hold, or the internal activity
/// state, which hv-spec derives for a stage B VP besides CR8 (`abi::apic::derived`).
pub proof fn lemma_shows_view<B: ControlBlock>(p: Seq<u8>, rec: Record<B>, cr8: u64, vp: Vp)
    requires
        shows(p, shown(rec, cr8)),
        forall|n: nat| #[trigger]
            known_register(n) && n != TSC && !(rec.apic && n == name::TSC_DEADLINE.0) ==> value(
                rec,
                n,
            ) == reg_value(vp.regs, n),
        cr8 as int == page_reads(vp)(name::CR8.0 as nat),
    ensures
        shows(p, page_reads(vp)),
{
    reveal(page_reads);
    let view = page_reads(vp);
    let regs = if stage_b(vp) {
        vp.regs.union_prefer_right(derived(vp))
    } else {
        vp.regs
    };
    assert forall|j: int| 0 <= j < WORDS implies #[trigger] word(p, j) == page_word(view, j) by {
        assert(word(p, j) == page_word(shown(rec, cr8), j));
        let n: nat = if 1 <= j <= 16 {
            (name::RAX.0 + j - 1) as nat
        } else if j == 17 {
            name::RIP.0 as nat
        } else if j == 18 {
            name::RFLAGS.0 as nat
        } else if 20 <= j < 32 {
            (name::XMM0.0 + (j - 20) / 2) as nat
        } else if 32 <= j < 44 {
            (name::ES.0 + (j - 32) / 2) as nat
        } else if j == 44 {
            name::CR0.0 as nat
        } else if j == 45 {
            name::CR3.0 as nat
        } else if j == 46 {
            name::CR4.0 as nat
        } else if j == 48 {
            name::EFER.0 as nat
        } else if j == 49 {
            name::DR7.0 as nat
        } else if j == 50 {
            name::PENDING_INTERRUPTION.0 as nat
        } else {
            name::INTERRUPT_STATE.0 as nat
        };
        if j != 47 {
            assert(known_register(n) && n != TSC);
            assert(value(rec, n) == reg_value(vp.regs, n));
            assert(reg_value(regs, n) == reg_value(vp.regs, n));
        }
    }
}

} // verus!
