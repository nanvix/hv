// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Translation of a child's linear addresses in the paging mode that its registers select.

use vstd::prelude::*;

use crate::access::{Access, permitted};
use crate::bits::{bit, mask};
use crate::memory::GpaReader;
use crate::regs::{Controls, Features, Regs};
use crate::translation::{Fault, Translation};
use crate::{ia32e, pae, paging32};

#[cfg(verus_only)]
use hv_hwspec::linear;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What a linear address maps to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mapping {
    /// Paging is off: the guest-physical address, which is the linear address truncated to 32
    /// bits.
    Unpaged(u64),
    /// Paging is on: the translation of the page that holds the address.
    Paged(Translation),
}

/// Translates `la` in the paging mode that `regs` select (SDM Vol. 3A Table 5-1): none with
/// CR0.PG = 0, 32-bit paging with CR4.PAE = 0, PAE paging with IA32_EFER.LME = 0, and otherwise
/// 4-level or 5-level paging. Unless it reports a word that it couldn't read, it read every word
/// that the translation reads.
pub fn walk<M: GpaReader>(mem: &M, features: &Features, regs: &Regs, la: u64) -> (r: Result<
    Mapping,
    Fault,
>)
    requires
        features.wf(),
    ensures
        spec::walk_matches_linear(mem, r, linear::translate(mem.mem(), features@, regs@, la)),
        r matches Err(Fault::Unreadable(gpa)) ==> spec::linear_reads(
            mem.mem(),
            features@,
            regs@,
            la,
            gpa,
        ),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            spec::linear_reads(mem.mem(), features@, regs@, la, gpa) ==> mem.readable(gpa),
{
    if !bit(regs.cr0, 31) {
        return Ok(Mapping::Unpaged(la & mask(31, 0)));
    }
    let c = Controls::new(features, regs);
    let walk = if !bit(regs.cr4, 5) {
        paging32::walk(mem, bit(regs.cr4, 4), features.pse36, c.maxphyaddr, regs.cr3, la)
    } else if !bit(regs.efer, 8) {
        pae::walk(mem, &c, &regs.pdptes, la)
    } else {
        ia32e::walk(mem, &c, regs.cr3, la)
    };
    match walk {
        Ok(t) => Ok(Mapping::Paged(t)),
        Err(fault) => Err(fault),
    }
}

/// Translates `la` for access `a`: the guest-physical address that it maps to, if the translation
/// permits the access.
pub fn translate<M: GpaReader>(
    mem: &M,
    features: &Features,
    regs: &Regs,
    la: u64,
    a: &Access,
) -> (r: Result<u64, Fault>)
    requires
        features.wf(),
    ensures
        spec::access_matches(mem, r, spec::model_access(mem.mem(), features@, regs@, la, a@)),
        r matches Err(Fault::Unreadable(gpa)) ==> spec::linear_reads(
            mem.mem(),
            features@,
            regs@,
            la,
            gpa,
        ),
{
    match walk(mem, features, regs, la) {
        Ok(Mapping::Unpaged(gpa)) => Ok(gpa),
        Ok(Mapping::Paged(t)) => if permitted(features, regs, &t, a) {
            Ok(t.page | (la & mask(t.size.shift() - 1, 0)))
        } else {
            Err(Fault::Denied)
        },
        Err(fault) => Err(fault),
    }
}

} // verus!
