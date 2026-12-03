// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! EPT (VMX) as a nested paging format. A page's entry holds its rights in bits 2:0 and its
//! memory type in bits 5:3, which the guest's PAT combines with unless IPAT (bit 6) is set (SDM
//! Vol. 3C §31.3.7.2).

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::memtype::{MemType as HwMemType, mtrr_type};
use hv_paging::ept::{Attrs, Ept};

use super::{MemType, NestedPaging, Rights};

verus! {

impl NestedPaging for Ept {
    open spec fn rights(attrs: Attrs) -> Rights {
        Rights { read: attrs.read, write: attrs.write, execute: attrs.execute }
    }

    /// The memory type that hv-hwspec decodes from the entry's memory-type field.
    open spec fn memtype(attrs: Attrs) -> Option<MemType> {
        match mtrr_type(attrs.memtype as u64) {
            Some(HwMemType::Uc) => Some(MemType::Uncacheable),
            Some(HwMemType::Wc) => Some(MemType::WriteCombining),
            Some(HwMemType::Wt) => Some(MemType::WriteThrough),
            Some(HwMemType::Wp) => Some(MemType::WriteProtected),
            Some(HwMemType::Wb) => Some(MemType::WriteBack),
            _ => None,
        }
    }

    open spec fn guest_pat(attrs: Attrs) -> bool {
        !attrs.ipat
    }

    open spec fn overrides_pat() -> bool {
        true
    }

    fn attrs(rights: Rights, memtype: MemType, guest_pat: bool) -> (attrs: Attrs) {
        let code: u8 = match memtype {
            MemType::Uncacheable => 0,
            MemType::WriteCombining => 1,
            MemType::WriteThrough => 4,
            MemType::WriteProtected => 5,
            MemType::WriteBack => 6,
        };
        Attrs {
            read: rights.read,
            write: rights.write,
            execute: rights.execute,
            memtype: code,
            ipat: !guest_pat,
            mark: false,
        }
    }
}

} // verus!
