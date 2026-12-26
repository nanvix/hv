// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which of the firmware's tables hv uses.

use super::Tables;
use crate::fadt::spec::spec_fadt;
use crate::hpet::spec::spec_hpet;
use crate::root_view::AcpiMemory;
use crate::root_view::spec::{found, single, unlisted};
use crate::rsdp::Rsdp;
use crate::wsmt::spec::promises;
use crate::{dmar, fadt, hpet, ivrs, madt, mcfg};
use vstd::prelude::*;

verus! {

/// `table` is the firmware's table with `signature`: the first that the root table lists, or none,
/// if it lists none and each table that it lists is valid. The root table is the XSDT where the
/// RSDP gives one, so this leaves out a table that only the RSDT lists there.
pub open spec fn firmwares<M: AcpiMemory>(
    mem: &M,
    rsdp: Rsdp,
    signature: Seq<u8>,
    table: Option<&[u8]>,
) -> bool {
    match table {
        Some(t) => found(mem, rsdp, signature) == Some(t@),
        None => unlisted(mem, rsdp, signature),
    }
}

/// `table` is the firmware's table with `signature`, as `firmwares` says, and the only one.
pub open spec fn only<M: AcpiMemory>(
    mem: &M,
    rsdp: Rsdp,
    signature: Seq<u8>,
    table: Option<&[u8]>,
) -> bool {
    match table {
        Some(t) => single(mem, rsdp, signature) == Some(t@),
        None => unlisted(mem, rsdp, signature),
    }
}

/// `tables` are the firmware's, which the RSDP `rsdp` leads to in `mem`: the MADT, the FADT, and
/// the HPET as their parsers read them, what all the WSMTs promise together, and the others' bytes.
/// The FADT, the DMAR, and the IVRS are the only ones of theirs, and so is the MCFG beside an IVRS.
pub open spec fn all<M: AcpiMemory>(mem: &M, rsdp: Rsdp, tables: Tables) -> bool {
    &&& firmwares(mem, rsdp, madt::SIGNATURE@, Some(tables.madt.spec_table()))
    &&& single(mem, rsdp, fadt::SIGNATURE@) matches Some(t) && tables.fadt == spec_fadt(t)
    &&& match tables.hpet {
        Some(hpet) => found(mem, rsdp, hpet::SIGNATURE@) matches Some(t) && hpet == spec_hpet(t),
        None => unlisted(mem, rsdp, hpet::SIGNATURE@),
    }
    &&& only(mem, rsdp, dmar::SIGNATURE@, tables.dmar)
    &&& only(mem, rsdp, ivrs::SIGNATURE@, tables.ivrs)
    &&& if tables.ivrs is Some {
        only(mem, rsdp, mcfg::SIGNATURE@, tables.mcfg)
    } else {
        firmwares(mem, rsdp, mcfg::SIGNATURE@, tables.mcfg)
    }
    &&& tables.wsmt == promises(mem, rsdp)
}

} // verus!
