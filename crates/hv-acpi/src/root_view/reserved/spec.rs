// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's e820 map must reserve.
use super::{PAGE, Reserved, ReservedKind};
use crate::bytes::spec::{spec_u16, spec_u64};
use crate::dmar::{FIXED_LEN, RMRR};
use crate::entries::spec::{entry_len, has_entry};
use crate::ivrs::spec::is_ivmd;
use crate::root_view::RootView;
use vstd::prelude::*;

verus! {

/// An RMRR's region, from its base to its last byte: page-aligned and nonempty.
pub open spec fn rmrr_ok(base: u64, limit: u64) -> bool {
    &&& base % PAGE == 0
    &&& limit % PAGE == PAGE - 1
    &&& base <= limit < u64::MAX
}

/// The RMRRs among the DMAR's remapping structures in `t[pos..end]`, as reserved ranges.
pub open spec fn rmrrs(t: Seq<u8>, pos: int, end: int) -> Seq<Reserved>
    decreases end - pos,
{
    if has_entry(t, pos, end, true) {
        let rest = rmrrs(t, pos + entry_len(t, pos, true), end);
        if spec_u16(t, pos) == RMRR {
            let (base, limit) = (spec_u64(t, pos + 8), spec_u64(t, pos + 16));
            seq![Reserved { start: base, end: (limit + 1) as u64, kind: ReservedKind::Rmrr }] + rest
        } else {
            rest
        }
    } else {
        seq![]
    }
}

/// The range of `length` bytes from `start` that an IVMD reports, rounded out to whole pages:
/// devices may use every page that it touches (Table 112).
pub open spec fn ivmd_range(start: u64, length: u64) -> Reserved {
    let end = start + length;
    Reserved {
        start: (start - start % PAGE) as u64,
        end: (end + (PAGE - end % (PAGE as int)) % (PAGE as int)) as u64,
        kind: ReservedKind::Ivmd,
    }
}

/// The ranges of the IVMDs among the IVRS's definition blocks in `t[pos..end]`, each that reports
/// any memory, rounded out to whole pages.
pub open spec fn ivmds(t: Seq<u8>, pos: int, end: int) -> Seq<Reserved>
    decreases end - pos,
{
    if has_entry(t, pos, end, true) {
        let rest = ivmds(t, pos + entry_len(t, pos, true), end);
        let length = spec_u64(t, pos + 24);
        if is_ivmd(t[pos]) && length != 0 {
            seq![ivmd_range(spec_u64(t, pos + 16), length)] + rest
        } else {
            rest
        }
    } else {
        seq![]
    }
}

/// The pages that hold the root's ACPI view.
pub open spec fn view_pages(view: RootView) -> Reserved {
    let end = view.rsdp + view.len;
    Reserved {
        start: (view.rsdp - view.rsdp % PAGE) as u64,
        end: (end + (PAGE - end % (PAGE as int)) % (PAGE as int)) as u64,
        kind: ReservedKind::Tables,
    }
}

/// What the root's e820 map must reserve: the RMRRs of the DMAR `dmar`, if hv found one, the
/// IVMDs' ranges of the IVRS `ivrs`, if hv found one, then the pages of the root's view.
pub open spec fn reserved(dmar: Option<Seq<u8>>, ivrs: Option<Seq<u8>>, view: RootView) -> Seq<
    Reserved,
> {
    let rmrrs = match dmar {
        Some(t) => rmrrs(t, FIXED_LEN as int, t.len() as int),
        None => seq![],
    };
    let ivmds = match ivrs {
        Some(t) => ivmds(t, crate::ivrs::FIXED_LEN as int, t.len() as int),
        None => seq![],
    };
    rmrrs + ivmds + seq![view_pages(view)]
}

/// `r` is a nonempty range of whole pages.
pub open spec fn pages(r: Reserved) -> bool {
    &&& r.start % PAGE == 0
    &&& r.end % PAGE == 0
    &&& r.start < r.end
}

} // verus!
