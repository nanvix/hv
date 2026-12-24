// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which of the firmware's tables hv uses.

use super::Tables;
use crate::fadt::spec::spec_fadt;
use crate::hpet::spec::spec_hpet;
use crate::root_view::AcpiMemory;
use crate::root_view::spec::{found, unlisted};
use crate::rsdp::Rsdp;
use crate::{dmar, fadt, hpet, ivrs, madt, mcfg};
use vstd::prelude::*;

verus! {

/// `table` is the firmware's table with `signature`: the first that the root table lists, or none,
/// if it lists none and each table that it lists is valid. hv leaves out a second one, and one that
/// only the RSDT lists where the RSDP gives an XSDT (#3046).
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

/// `tables` are the firmware's, which the RSDP `rsdp` leads to in `mem`: the MADT, the FADT, and
/// the HPET as their parsers read them, and the others' bytes.
pub open spec fn all<M: AcpiMemory>(mem: &M, rsdp: Rsdp, tables: Tables) -> bool {
    &&& firmwares(mem, rsdp, madt::SIGNATURE@, Some(tables.madt.spec_table()))
    &&& match tables.fadt {
        Some(fadt) => found(mem, rsdp, fadt::SIGNATURE@) matches Some(t) && fadt == spec_fadt(t),
        None => unlisted(mem, rsdp, fadt::SIGNATURE@),
    }
    &&& match tables.hpet {
        Some(hpet) => found(mem, rsdp, hpet::SIGNATURE@) matches Some(t) && hpet == spec_hpet(t),
        None => unlisted(mem, rsdp, hpet::SIGNATURE@),
    }
    &&& firmwares(mem, rsdp, dmar::SIGNATURE@, tables.dmar)
    &&& firmwares(mem, rsdp, ivrs::SIGNATURE@, tables.ivrs)
    &&& firmwares(mem, rsdp, mcfg::SIGNATURE@, tables.mcfg)
}

} // verus!
