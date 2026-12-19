// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_abi_verus::run_page::register_page as page;
use hv_spec::abi::decode::vp::{dirty, dirty_wf, page_regs};
use hv_spec::abi::decode::{le_u32, le_u64, le_u128};
use hv_spec::prim::*;
use vstd::prelude::*;

use super::super::spec::regs_of;
use super::{HEADER, dirty_name, shows, word};

verus! {

/// The first `n` of fields `f` name a register page's fields, in increasing order, each below
/// `next`: `dirty_fields`' fields so far, before a group whose first register is `next` or above.
pub(super) closed spec fn ordered(f: Seq<(u32, u128)>, n: int, next: int) -> bool {
    &&& forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] f[k].0 as nat) && f[k].0 < next
    &&& forall|a: int, b: int| #![trigger f[a], f[b]] 0 <= a < b < n ==> f[a].0 < f[b].0
}

/// No fields yet: their registers are none, and they are in order.
pub(super) proof fn lemma_no_fields(f: Seq<(u32, u128)>)
    ensures
        regs_of(f.take(0)) == Map::<RegId, int>::empty(),
        ordered(f, 0, 0),
{
    assert(f.take(0) =~= Seq::<(u32, u128)>::empty());
}

/// Fields in order, each below `lo`, stay in order when `group` appends registers `first` to
/// `first + r - n - 1` to them, which are all a register page's fields, from `lo` on.
pub(super) proof fn lemma_ordered_group(
    before: Seq<(u32, u128)>,
    after: Seq<(u32, u128)>,
    n: int,
    r: int,
    lo: int,
    first: int,
    count: int,
)
    requires
        ordered(before, n, lo),
        0 <= n <= r <= n + count,
        n <= before.len(),
        n <= after.len(),
        0 <= lo <= first,
        after.take(n) == before.take(n),
        forall|k: int| n <= k < r ==> #[trigger] after[k].0 == first + (k - n),
        forall|x: nat| first <= x < first + count ==> #[trigger] dirty_name(x),
    ensures
        ordered(after, r, first + count),
{
    assert forall|k: int| 0 <= k < n implies #[trigger] after[k] == before[k] by {
        assert(after.take(n)[k] == before.take(n)[k]);
    }
    assert forall|k: int| 0 <= k < r implies dirty_name(#[trigger] after[k].0 as nat) && after[k].0
        < first + count by {
        if n <= k {
            assert(dirty_name((first + (k - n)) as nat));
        }
    }
}

/// Fields in order are a register page's fields, each named once.
pub(super) proof fn lemma_ordered(f: Seq<(u32, u128)>, n: int, next: int)
    requires
        ordered(f, n, next),
    ensures
        forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] f[k].0 as nat),
        forall|a: int, b: int| #![trigger f[a], f[b]] 0 <= a < b < n ==> f[a].0 != f[b].0,
{
}

/// The registers that register page `p`, with dirty bits `bits`, marks dirty: those of each group
/// whose bit is set, in the page's order, as `dirty_fields` takes them.
pub(super) proof fn lemma_dirty_groups(p: Seq<u8>, bits: u32)
    requires
        bits == le_u32(p, 4),
    ensures
        dirty(p) == Map::<RegId, int>::empty().union_prefer_right(
            if bits & page::DIRTY_GENERAL_PURPOSE != 0 {
                page_regs(p, name::RAX.0 as nat, 16, 8, 8)
            } else {
                Map::<RegId, int>::empty()
            },
        ).union_prefer_right(
            if bits & page::DIRTY_INSTRUCTION_POINTER != 0 {
                page_regs(p, name::RIP.0 as nat, 1, 136, 8)
            } else {
                Map::<RegId, int>::empty()
            },
        ).union_prefer_right(
            if bits & page::DIRTY_FLAGS != 0 {
                page_regs(p, name::RFLAGS.0 as nat, 1, 144, 8)
            } else {
                Map::<RegId, int>::empty()
            },
        ).union_prefer_right(
            if bits & page::DIRTY_XMM != 0 {
                page_regs(p, name::XMM0.0 as nat, 6, 160, 16)
            } else {
                Map::<RegId, int>::empty()
            },
        ).union_prefer_right(
            if bits & page::DIRTY_SEGMENTS != 0 {
                page_regs(p, name::ES.0 as nat, 6, 256, 16)
            } else {
                Map::<RegId, int>::empty()
            },
        ),
{
    let gp = if bits & page::DIRTY_GENERAL_PURPOSE != 0 {
        page_regs(p, name::RAX.0 as nat, 16, 8, 8)
    } else {
        Map::<RegId, int>::empty()
    };
    assert(Map::<RegId, int>::empty().union_prefer_right(gp) =~= gp);
}

/// Appending register `first + k` of a group, with its value at `off + width * k` in register page
/// `p`, to fields that hold the group's first `k` registers after `n` others extends them by it.
pub(super) proof fn lemma_group_step(
    before: Seq<(u32, u128)>,
    mid: Seq<(u32, u128)>,
    after: Seq<(u32, u128)>,
    p: Seq<u8>,
    n: int,
    k: int,
    first: nat,
    off: int,
    width: int,
    value: u128,
)
    requires
        0 <= n,
        0 <= k,
        n + k < mid.len(),
        first + k <= u32::MAX,
        mid.take(n) == before.take(n),
        regs_of(mid.take(n + k)) == regs_of(before.take(n)).union_prefer_right(
            page_regs(p, first, k as nat, off, width),
        ),
        forall|j: int| n <= j < n + k ==> #[trigger] mid[j].0 == first + (j - n),
        value as int == if width == 16 {
            le_u128(p, off + width * k) as int
        } else {
            le_u64(p, off + width * k) as int
        },
        after == mid.update(n + k, ((first + k) as u32, value)),
    ensures
        after.take(n) == before.take(n),
        regs_of(after.take(n + k + 1)) == regs_of(before.take(n)).union_prefer_right(
            page_regs(p, first, (k + 1) as nat, off, width),
        ),
        forall|j: int| n <= j < n + k + 1 ==> #[trigger] after[j].0 == first + (j - n),
{
    assert(after.take(n) =~= mid.take(n));
    assert(after.take(n + k) =~= mid.take(n + k));
    assert(after.take(n + k + 1).drop_last() =~= after.take(n + k));
    let regs = regs_of(before.take(n));
    let group = page_regs(p, first, k as nat, off, width);
    assert(regs.union_prefer_right(group).insert((first + k) as nat, value as int)
        =~= regs.union_prefer_right(group.insert((first + k) as nat, value as int)));
}

/// A register page that hv rewrote marks no field dirty and sets no reserved dirty bit: the calls
/// that take its dirty fields take none.
pub proof fn lemma_shows(p: Seq<u8>, value: spec_fn(nat) -> int)
    requires
        shows(p, value),
    ensures
        dirty_wf(p),
        dirty(p) == Map::<RegId, int>::empty(),
{
    assert(word(p, 0) == HEADER);
    let (low, high) = (le_u32(p, 0), le_u32(p, 4));
    assert(high == 0) by (bit_vector)
        requires
            (low as u64) | ((high as u64) << 32u64) == 0x1_0001u64,
    ;
    let bits = le_u32(p, 4);
    assert(bits & page::DIRTY_RESERVED == 0) by (bit_vector)
        requires
            bits == 0,
    ;
    assert forall|bit: u32| #[trigger] (bits & bit) == 0 by {
        assert(bits & bit == 0) by (bit_vector)
            requires
                bits == 0,
        ;
    }
    assert(dirty(p) =~= Map::<RegId, int>::empty());
}

} // verus!
