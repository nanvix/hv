// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whether a translation permits an access (SDM Vol. 3A §5.6).

use vstd::prelude::*;

use crate::bits::bit;
use crate::regs::{Controls, Features, Regs};
use crate::translation::Translation;

#[cfg(verus_only)]
use hv_hwspec::{linear, paging, pkeys};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The kind of a memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
    /// An instruction fetch.
    Execute,
}

/// An access through a linear address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub kind: AccessKind,
    /// CPL = 3.
    pub cpl3: bool,
    /// An implicit supervisor-mode access, such as to the GDT or the IDT, at any CPL.
    pub implicit: bool,
    /// EFLAGS.AC.
    pub ac: bool,
}

/// Whether the access rights of `t` permit `a` (§5.6.1).
fn rights_allow(c: &Controls, t: &Translation, a: &Access) -> (allowed: bool)
    ensures
        allowed == paging::access_allowed(c@, t@, a@),
{
    let r = t.rights;
    let supervisor = !a.cpl3 || a.implicit;
    let smap_allows = !c.smap || (a.ac && !a.implicit);
    let xd_allows = !c.nxe || !r.execute_disable;
    match a.kind {
        AccessKind::Read => if supervisor {
            !r.user || smap_allows
        } else {
            r.user
        },
        AccessKind::Write => if supervisor {
            (!r.user || smap_allows) && (!c.wp || r.writable)
        } else {
            r.user && r.writable
        },
        AccessKind::Execute => if supervisor {
            (!r.user || !c.smep) && xd_allows
        } else {
            r.user && xd_allows
        },
    }
}

/// Whether the protection key of `t` permits `a`, with PKRU = `pkru` applying to user-mode
/// addresses if `pke`, and IA32_PKRS = `pkrs` to supervisor-mode ones if `pks` (§5.6.2).
fn key_allows(
    pke: bool,
    pks: bool,
    wp: bool,
    pkru: u64,
    pkrs: u64,
    t: &Translation,
    a: &Access,
) -> (allowed: bool)
    requires
        t.pkey < 16,
    ensures
        allowed == pkeys::key_allows(pkeys::KeyRegs { pke, pks, wp, pkru, pkrs }, t@, a@),
{
    let (enabled, keys) = if t.rights.user {
        (pke, pkru)
    } else {
        (pks, pkrs)
    };
    let access_disable = bit(keys, 2 * t.pkey);
    let write_disable = bit(keys, 2 * t.pkey + 1);
    match a.kind {
        AccessKind::Execute => true,
        AccessKind::Read => !enabled || !access_disable,
        AccessKind::Write => !enabled || (!access_disable && !(write_disable && ((a.cpl3
            && !a.implicit) || wp))),
    }
}

/// Whether translation `t`, from a walk with `regs`, permits access `a`: by its access rights,
/// and with 4-level and 5-level paging by its protection key.
pub fn permitted(features: &Features, regs: &Regs, t: &Translation, a: &Access) -> (allowed: bool)
    requires
        features.wf(),
        t.pkey < 16,
    ensures
        allowed == linear::access_permitted(features@, regs@, t@, a@),
{
    let c = Controls::new(features, regs);
    let keyed = bit(regs.cr0, 31) && bit(regs.cr4, 5) && bit(regs.efer, 8);
    let pke = keyed && bit(regs.cr4, 22);
    let pks = keyed && bit(regs.cr4, 24);
    rights_allow(&c, t, a) && key_allows(pke, pks, c.wp, regs.pkru as u64, regs.pkrs, t, a)
}

} // verus!
