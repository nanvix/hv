// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whose fault a nested page fault with RSV set is (EXITINFO1 bit 3, APM Vol. 2 §15.25.7). An entry
//! of hv's tables that sets a reserved bit causes one, which `proofs`' `lemma_hw_entry` rules out.
//! So may an address that the processor refuses, such as one of a guest's that its walk doesn't
//! reach. `malformed_in` walks the tables to tell the two apart, as Linux's KVM does
//! (`handle_mmio_page_fault`).

use hv_hwspec::addr::PhysAddr;
#[cfg(verus_only)]
use hv_hwspec::addr::{Perms, PhysMem};
#[cfg(verus_only)]
use hv_hwspec::bits::mask;
use hv_hwspec::svm::npt::NptCaps;
#[cfg(verus_only)]
use hv_hwspec::svm::npt::{npt_entry_perms, npt_reserved, npt_walk, npt_walk_from};
#[cfg(verus_only)]
use hv_hwspec::table::{entry_addr, table_index};
use vstd::prelude::*;

use super::ADDR;
#[cfg(verus_only)]
use super::proofs::lemma_hw_bits;
use crate::mem::Load;
use crate::table::index;
#[cfg(verus_only)]
use crate::x64::proofs::lemma_entry_addr;

#[cfg(test)]
mod tests;

verus! {

/// `mem` gave each entry of `loads` for the entry at its address: a walk's record is of its loads.
pub open spec fn given<L: Load>(mem: &L, loads: Seq<(PhysAddr, u64)>) -> bool {
    forall|i: int| 0 <= i < loads.len() ==> mem.gave(#[trigger] loads[i].0, loads[i].1)
}

/// Physical memory `pm` holds what a walk loaded: each entry, at its address.
pub open spec fn holds(pm: PhysMem, loads: Seq<(PhysAddr, u64)>) -> bool {
    forall|i: int| 0 <= i < loads.len() ==> pm(#[trigger] loads[i].0) == loads[i].1
}

proof fn lemma_holds_push(pm: PhysMem, loads: Seq<(PhysAddr, u64)>, at: PhysAddr, entry: u64)
    requires
        holds(pm, loads.push((at, entry))),
    ensures
        holds(pm, loads),
        pm(at) == entry,
{
    let all = loads.push((at, entry));
    assert(all[loads.len() as int].0 == at && all[loads.len() as int].1 == entry);
    assert forall|i: int| 0 <= i < loads.len() implies pm(#[trigger] loads[i].0) == loads[i].1 by {
        assert(all[i] == loads[i]);
    }
}

/// Whether present entry `entry` at `level` sets a reserved bit on a host with `caps`
/// (hv-hwspec's `npt_reserved`).
fn reserved(caps: &NptCaps, entry: u64, level: u64) -> (r: bool)
    requires
        1 <= level <= 4,
        12 <= caps.phys_width <= 52,
    ensures
        r == npt_reserved(*caps, entry, level as nat),
{
    let high = (u64::MAX >> 12) & (u64::MAX << caps.phys_width);
    let large = entry & 0x80 != 0;
    proof {
        lemma_hw_bits(entry);
        assert(mask(51, caps.phys_width) == (u64::MAX >> 12u64) & (u64::MAX << caps.phys_width));
    }
    (caps.phys_width < 52 && entry & high != 0) || (!caps.nxe && entry >> 63 != 0) || (level == 4
        && entry & 0x180 != 0) || (level == 3 && large && (!caps.page_1g || entry & 0x3fff_e000
        != 0)) || (level == 2 && large && entry & 0x1f_e000 != 0)
}

/// Whether the nested walk of `gpa` through the 4-level tables whose root is at `root`, on a host
/// with `caps`, reads an entry that sets a reserved bit, so that the tables explain a fault with
/// RSV set. It loads one entry per level from `mem` and takes no lock, as hv-ept's `lookup_in`
/// does, whose terms for its callers it shares. Also gives, for the proofs, what it loaded
/// ([`given`]): in any memory that holds that, hardware's walk ends at a reserved bit exactly where
/// this one says. `root` is the table's address, without N_CR3's other bits. A `gpa` past the
/// walk's reach selects its entries by the bits within.
pub fn malformed_in<L: Load>(mem: &L, root: u64, gpa: u64, caps: &NptCaps) -> (r: (
    bool,
    Ghost<Seq<(PhysAddr, u64)>>,
))
    requires
        12 <= caps.phys_width <= 52,
        !caps.la57,
        root % 0x1000 == 0,
        root < 0x10_0000_0000_0000,
    ensures
        given(mem, r.1@),
        forall|pm: PhysMem| #[trigger]
            holds(pm, r.1@) ==> r.0 == (npt_walk(pm, *caps, root, gpa) is Reserved),
{
    let mut table = root;
    let mut level: u64 = 4;
    let ghost mut loads: Seq<(PhysAddr, u64)> = Seq::empty();
    let ghost mut perms = Perms::all();
    proof {
        hv_hwspec::bits::proofs::lemma_address_masks();
    }
    loop
        invariant
            1 <= level <= 4,
            12 <= caps.phys_width <= 52,
            !caps.la57,
            mask(51, 12) == ADDR,
            table % 0x1000 == 0,
            table < 0x10_0000_0000_0000,
            given(mem, loads),
            forall|pm: PhysMem| #[trigger]
                holds(pm, loads) ==> npt_walk(pm, *caps, root, gpa) == npt_walk_from(
                    pm,
                    *caps,
                    gpa,
                    level as nat,
                    table,
                    perms,
                ),
        decreases level,
    {
        let entry = mem.load(table, index(gpa, level));
        let ghost at = entry_addr(table, gpa, level as nat);
        let ghost before = loads;
        proof {
            let i = table_index(gpa, level as nat);
            lemma_entry_addr(table, gpa, level as nat);
            assert(table | (i << 3) == (table + 8 * i) as u64) by (bit_vector)
                requires
                    table % 0x1000 == 0,
                    table < 0x10_0000_0000_0000,
                    i < 512,
            ;
            loads = loads.push((at, entry));
            assert forall|k: int| 0 <= k < loads.len() implies mem.gave(
                #[trigger] loads[k].0,
                loads[k].1,
            ) by {
                if k < before.len() {
                    assert(loads[k] == before[k]);
                }
            }
            perms = perms.and(npt_entry_perms(*caps, entry));
            lemma_hw_bits(entry);
            assert forall|pm: PhysMem| #[trigger] holds(pm, loads) implies holds(pm, before) && pm(
                at,
            ) == entry by {
                lemma_holds_push(pm, before, at, entry);
            }
        }
        if entry & 1 == 0 {
            return (false, Ghost(loads));
        }
        if reserved(caps, entry, level) {
            return (true, Ghost(loads));
        }
        if level == 1 || (level != 4 && entry & 0x80 != 0) {
            return (false, Ghost(loads));
        }
        table = entry & ADDR;
        level -= 1;
        assert((entry & 0x000f_ffff_ffff_f000) % 0x1000 == 0 && (entry & 0x000f_ffff_ffff_f000)
            < 0x10_0000_0000_0000) by (bit_vector);
    }
}

} // verus!
