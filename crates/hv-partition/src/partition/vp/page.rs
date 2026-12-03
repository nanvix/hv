// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's register page (docs/abi.md, "Page 1, registers"): the fields that the VMM changed there,
//! by their dirty bits. The calls on a VP's registers copy the page while the VP is still, and act
//! on the copy alone.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::run_page::register_page as bits;
use hv_hypercall::page::{Page, read_u32, read_u64};
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{dirty, dirty_wf, page_regs};
#[cfg(verus_only)]
use hv_spec::abi::decode::{le_u64, le_u128};
#[cfg(verus_only)]
use hv_spec::prim::RegId;
use vstd::prelude::*;

#[cfg(verus_only)]
use super::spec::regs_of;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The most dirty fields that a register page holds: 16 general registers, RIP, RFLAGS, XMM0 to
/// XMM5, and six segments.
pub const DIRTY_MAX: usize = 30;

/// Register `n` is one of a register page's fields: a general register, RIP, RFLAGS, XMM0 to
/// XMM5, or a segment.
pub open spec fn dirty_name(n: nat) -> bool {
    ||| name::RAX.0 <= n <= name::RFLAGS.0
    ||| name::XMM0.0 <= n < name::XMM0.0 + 6
    ||| name::ES.0 <= n < name::ES.0 + 6
}

/// The little-endian `u128` at `page[off..off + 16]`.
pub fn read_u128(page: &Page, off: usize) -> (v: u128)
    requires
        off + 16 <= PAGE_SIZE,
    ensures
        v == le_u128(page@, off as int),
{
    (read_u64(page, off) as u128) | ((read_u64(page, off + 8) as u128) << 64)
}

/// Appends registers `first` to `first + count - 1` of register page `page`, `width` bytes each
/// from offset `off`, to the `n` fields of `fields` if `dirty`, and returns the fields' number.
#[allow(clippy::too_many_arguments, reason = "a group's place in the page, and the fields so far")]
fn group(
    page: &Page,
    fields: &mut [(u32, u128); DIRTY_MAX],
    n: usize,
    dirty: bool,
    first: u32,
    count: usize,
    off: usize,
    width: usize,
) -> (r: usize)
    requires
        n + count <= DIRTY_MAX,
        off + width * count <= PAGE_SIZE,
        width == 8 || width == 16,
        first as nat + count <= u32::MAX,
    ensures
        r == if dirty {
            n + count
        } else {
            n as int
        },
        final(fields)@.take(n as int) == old(fields)@.take(n as int),
        regs_of(final(fields)@.take(r as int)) == regs_of(
            old(fields)@.take(n as int),
        ).union_prefer_right(
            if dirty {
                page_regs(page@, first as nat, count as nat, off as int, width as int)
            } else {
                Map::<RegId, int>::empty()
            },
        ),
        forall|k: int| n <= k < r ==> #[trigger] final(fields)@[k].0 == first + (k - n),
{
    let ghost before = fields@;
    if !dirty {
        proof {
            assert(regs_of(before.take(n as int)).union_prefer_right(Map::<RegId, int>::empty())
                =~= regs_of(before.take(n as int)));
        }
        return n;
    }
    let mut k: usize = 0;
    while k < count
        invariant
            n + count <= DIRTY_MAX,
            off + width * count <= PAGE_SIZE,
            width == 8 || width == 16,
            first as nat + count <= u32::MAX,
            k <= count,
            fields@.take(n as int) == before.take(n as int),
            regs_of(fields@.take(n + k)) == regs_of(before.take(n as int)).union_prefer_right(
                page_regs(page@, first as nat, k as nat, off as int, width as int),
            ),
            forall|j: int| n <= j < n + k ==> #[trigger] fields@[j].0 == first + (j - n),
        decreases count - k,
    {
        let at = off + width * k;
        let value = if width == 16 {
            read_u128(page, at)
        } else {
            read_u64(page, at) as u128
        };
        let ghost mid = fields@;
        fields[n + k] = (first + k as u32, value);
        proof {
            proofs::lemma_group_step(
                before,
                mid,
                fields@,
                page@,
                n as int,
                k as int,
                first as nat,
                off as int,
                width as int,
                value,
            );
        }
        k += 1;
    }
    n + count
}

/// The dirty fields of register page `page`, into `fields`, and how many: those of each group whose
/// dirty bit is set, in the page's order, or `None` if the page sets a reserved dirty bit.
pub fn dirty_fields(page: &Page, fields: &mut [(u32, u128); DIRTY_MAX]) -> (r: Option<usize>)
    ensures
        r is Some == dirty_wf(page@),
        r matches Some(n) ==> {
            &&& n <= DIRTY_MAX
            &&& regs_of(final(fields)@.take(n as int)) == dirty(page@)
            &&& forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] final(fields)@[k].0 as nat)
            &&& forall|a: int, b: int|
                #![trigger final(fields)@[a], final(fields)@[b]]
                0 <= a < b < n ==> final(fields)@[a].0 != final(fields)@[b].0
        },
{
    let set = read_u32(page, 4);
    if set & bits::DIRTY_RESERVED != 0 {
        return None;
    }
    let ghost f0 = fields@;
    let n1 = group(page, fields, 0, set & bits::DIRTY_GENERAL_PURPOSE != 0, name::RAX.0, 16, 8, 8);
    let ghost f1 = fields@;
    let n2 = group(
        page,
        fields,
        n1,
        set & bits::DIRTY_INSTRUCTION_POINTER != 0,
        name::RIP.0,
        1,
        136,
        8,
    );
    let ghost f2 = fields@;
    let n3 = group(page, fields, n2, set & bits::DIRTY_FLAGS != 0, name::RFLAGS.0, 1, 144, 8);
    let ghost f3 = fields@;
    let n4 = group(page, fields, n3, set & bits::DIRTY_XMM != 0, name::XMM0.0, 6, 160, 16);
    let ghost f4 = fields@;
    let n5 = group(page, fields, n4, set & bits::DIRTY_SEGMENTS != 0, name::ES.0, 6, 256, 16);
    proof {
        let f5 = fields@;
        assert(f0.take(0) =~= Seq::<(u32, u128)>::empty());
        let g1 = regs_of(f1.take(n1 as int));
        assert(g1 =~= if set & bits::DIRTY_GENERAL_PURPOSE != 0 {
            page_regs(page@, name::RAX.0 as nat, 16, 8, 8)
        } else {
            Map::<RegId, int>::empty()
        });
        assert(name::RIP.0 == name::RAX.0 + 0x10 && name::RFLAGS.0 == name::RAX.0 + 0x11);
        assert(regs_of(f5.take(n5 as int)) == dirty(page@));
        assert forall|k: int| 0 <= k < n5 implies dirty_name(#[trigger] f5[k].0 as nat) by {
            if k < n4 {
                assert(f5[k] == f4.take(n4 as int)[k]);
            }
            if k < n3 {
                assert(f4[k] == f3.take(n3 as int)[k]);
            }
            if k < n2 {
                assert(f3[k] == f2.take(n2 as int)[k]);
            }
            if k < n1 {
                assert(f2[k] == f1.take(n1 as int)[k]);
            }
        }
        assert forall|a: int, b: int| #![trigger f5[a], f5[b]] 0 <= a < b < n5 implies f5[a].0
            != f5[b].0 by {
            if b < n4 {
                assert(f5[a] == f4.take(n4 as int)[a] && f5[b] == f4.take(n4 as int)[b]);
            }
            if b < n3 {
                assert(f4[a] == f3.take(n3 as int)[a] && f4[b] == f3.take(n3 as int)[b]);
            }
            if b < n2 {
                assert(f3[a] == f2.take(n2 as int)[a] && f3[b] == f2.take(n2 as int)[b]);
            }
            if b < n1 {
                assert(f2[a] == f1.take(n1 as int)[a] && f2[b] == f1.take(n1 as int)[b]);
            }
            if a < n4 {
                assert(f5[a] == f4.take(n4 as int)[a]);
            }
            if a < n3 {
                assert(f4[a] == f3.take(n3 as int)[a]);
            }
            if a < n2 {
                assert(f3[a] == f2.take(n2 as int)[a]);
            }
            if a < n1 {
                assert(f2[a] == f1.take(n1 as int)[a]);
            }
        }
    }
    Some(n5)
}

} // verus!
