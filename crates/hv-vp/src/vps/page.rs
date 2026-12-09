// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's register page as hv writes it (docs/abi.md, "Page 1, registers"): TLFS
//! `HV_X64_REGISTER_PAGE`, version 1, valid, with no field dirty and each register as
//! GetVpRegisters reads it from the VP's record (`regs::read`). hv rewrites it when a call changes
//! the VP's state and at every exit, so that the VMM's copy of the registers stays current
//! (hv-partition's `page::shows`).

use vstd::prelude::*;

use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_hypercall::page::spec::le_bytes;
use hv_hypercall::page::{Page, write_u64};
use hv_partition::partition::vp::page::{HEADER, WORDS, WRITTEN};
#[cfg(verus_only)]
use hv_partition::partition::vp::page::{page_word, reads, shows, word};
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi::decode::le_u64;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::reg_value;
#[cfg(verus_only)]
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;

use super::blocks::Blocks;
use super::regs::read;
#[cfg(verus_only)]
use super::regs::spec::value;
use crate::directory::Records;
use crate::record::Record;

verus! {

/// The values of the registers of record `rec`, by name (`regs::spec::value`).
pub open spec fn values<B: ControlBlock>(rec: Record<B>) -> spec_fn(nat) -> int {
    |n: nat| value(rec, n)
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

/// Word `j` of the register page of the VP whose record is `rec`.
fn word_of<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, j: usize) -> (w: u64)
    requires
        rec.areas::<M>(),
        j < WORDS,
    ensures
        w == page_word(values(*rec), j as int),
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
        read::<B, M>(rec, name::CR8.0) as u64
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

/// The register page of the VP whose record is `rec`, in `page`'s first `WRITTEN` bytes: the
/// bytes that `rewrite` writes. It leaves the rest of `page` as it was.
pub fn encode<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, page: &mut Page)
    requires
        rec.areas::<M>(),
    ensures
        forall|j: int|
            0 <= j < WORDS ==> #[trigger] word(final(page)@, j) == page_word(values(*rec), j),
{
    let mut j: usize = 0;
    while j < WORDS
        invariant
            j <= WORDS,
            rec.areas::<M>(),
            forall|k: int| 0 <= k < j ==> #[trigger] word(page@, k) == page_word(values(*rec), k),
        decreases WORDS - j,
    {
        let w = word_of::<B, M>(rec, j);
        let ghost before = page@;
        write_u64(page, 8 * j, w);
        proof {
            assert forall|k: int| 0 <= k < j + 1 implies #[trigger] word(page@, k) == page_word(
                values(*rec),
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

/// Rewrites the register page of the VP whose record is `rec` from the record, with no field
/// dirty, and returns the bytes that it wrote there.
///
/// # Safety
///
/// The VP's run page is the root's RAM: CreateVp checked it, and the partition table keeps it the
/// root's while the VP exists (hv-partition's `Vps::in_run_page`).
pub unsafe fn rewrite<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(rec: &Record<B>) -> (r:
    Ghost<Seq<u8>>)
    requires
        rec.areas::<M>(),
    ensures
        shows(r@, values(*rec)),
{
    let mut page: Page = [0u8;PAGE_SIZE];
    encode::<B, M>(rec, &mut page);
    let all: &[u8] = &page;
    let bytes = &all[..WRITTEN];
    // SAFETY: as the caller guarantees.
    unsafe { M::write_root(rec.run_page[1], bytes) };
    let ghost written = page@.take(WRITTEN as int);
    proof {
        assert forall|j: int| 0 <= j < WORDS implies #[trigger] word(written, j) == page_word(
            values(*rec),
            j,
        ) by {
            assert forall|b: int| 8 * j <= b < 8 * j + 8 implies #[trigger] written[b]
                == page@[b] by {}
            assert(word(written, j) == word(page@, j));
        }
    }
    Ghost(written)
}

/// A page that shows the registers of record `rec` shows those of a view `regs` that the record
/// holds: the page's registers are v0's, and none is the TSC or IA32_TSC_DEADLINE, which a stage B
/// VP's record doesn't hold.
pub proof fn lemma_shows_view<B: ControlBlock>(p: Seq<u8>, rec: Record<B>, regs: Regs)
    requires
        shows(p, values(rec)),
        forall|n: nat| #[trigger]
            known_register(n) && n != TSC && !(rec.apic && n == name::TSC_DEADLINE.0) ==> value(
                rec,
                n,
            ) == reg_value(regs, n),
    ensures
        shows(p, reads(regs)),
{
    let view = reads(regs);
    assert forall|j: int| 0 <= j < WORDS implies #[trigger] word(p, j) == page_word(view, j) by {
        assert(word(p, j) == page_word(values(rec), j));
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
        } else if j == 47 {
            name::CR8.0 as nat
        } else if j == 48 {
            name::EFER.0 as nat
        } else if j == 49 {
            name::DR7.0 as nat
        } else if j == 50 {
            name::PENDING_INTERRUPTION.0 as nat
        } else {
            name::INTERRUPT_STATE.0 as nat
        };
        assert(known_register(n) && n != TSC);
        assert(value(rec, n) == reg_value(regs, n));
    }
}

} // verus!
