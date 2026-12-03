// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Protection keys (SDM Vol. 3A §5.6.2).
//!
//! With 4-level and 5-level paging, the protection key of a translation selects two bits of a
//! register: PKRU for user-mode addresses, if CR4.PKE = 1, and IA32_PKRS for supervisor-mode
//! addresses, if CR4.PKS = 1. Bits 2i and 2i + 1 are the access-disable (AD) and write-disable
//! (WD) bits of key i. They restrict data accesses beyond the access rights of
//! `paging::access_allowed`; instruction fetches are never restricted.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::paging::*;

verus! {

/// The controls and registers that protection keys depend on.
pub struct KeyRegs {
    /// CR4.PKE: PKRU applies to user-mode addresses.
    pub pke: bool,
    /// CR4.PKS: IA32_PKRS applies to supervisor-mode addresses.
    pub pks: bool,
    /// CR0.WP: write-disable bits also apply to supervisor-mode writes.
    pub wp: bool,
    /// PKRU.
    pub pkru: u64,
    /// IA32_PKRS.
    pub pkrs: u64,
}

/// Whether the protection key of translation `t` permits access `a` (§5.6.2). If AD = 1, no data
/// access is permitted; if WD = 1, user-mode writes are not permitted, and neither are
/// supervisor-mode writes with CR0.WP = 1.
pub open spec fn key_allows(k: KeyRegs, t: Translation, a: Access) -> bool {
    let (enabled, keys) = if t.rights.user {
        (k.pke, k.pkru)
    } else {
        (k.pks, k.pkrs)
    };
    let access_disable = bit(keys, (2 * t.pkey) as u64);
    let write_disable = bit(keys, (2 * t.pkey + 1) as u64);
    match a.kind {
        AccessKind::Execute => true,
        AccessKind::Read => !enabled || !access_disable,
        AccessKind::Write => !enabled || (!access_disable && !(write_disable && (!a.supervisor()
            || k.wp))),
    }
}

} // verus!
