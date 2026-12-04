// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of the capability registers, and the requirements hv checks.

use hv_hwspec::bits::*;
use hv_hwspec::vtd::VtdCaps;
use vstd::prelude::*;

use super::*;

verus! {

/// The capabilities that the version register `ver` (VER_REG) and the capability registers `cap`
/// (CAP_REG) and `ecap` (ECAP_REG) report on a platform whose DMAR reports `host_address_width`
/// (§8.1, §11.4.1 to §11.4.3).
pub open spec fn spec_caps(host_address_width: u8, ver: u32, cap: u64, ecap: u64) -> Caps {
    Caps {
        haw: (host_address_width + 1) as u64,
        nd: bits(cap, 2, 0),
        rwbf: bit(cap, 4),
        cm: bit(cap, 7),
        plmr: bit(cap, 5),
        phmr: bit(cap, 6),
        sagaw: bits(cap, 12, 8),
        mgaw: (bits(cap, 21, 16) + 1) as u64,
        fro: (bits(cap, 33, 24) * 16) as u64,
        page_2m: bit(cap, 34),
        page_1g: bit(cap, 35),
        psi: bit(cap, 39),
        nfr: (bits(cap, 47, 40) + 1) as u64,
        mamv: bits(cap, 53, 48),
        drd: bit(cap, 55),
        dwd: bit(cap, 54),
        major_version: bits(ver as u64, 7, 4),
        coherent: bit(ecap, 0),
        qi: bit(ecap, 1),
        device_tlb: bit(ecap, 2),
        pass_through: bit(ecap, 6),
        snoop_control: bit(ecap, 7),
    }
}

impl View for Caps {
    type V = VtdCaps;

    open spec fn view(&self) -> VtdCaps {
        VtdCaps {
            haw: self.haw,
            mgaw: self.mgaw,
            sagaw: self.sagaw,
            page_2m: self.page_2m,
            page_1g: self.page_1g,
            nd: self.nd,
            pass_through: self.pass_through,
            device_tlb: self.device_tlb,
            snoop_control: self.snoop_control,
            psi: self.psi,
            mamv: self.mamv,
            drd: self.drd,
            dwd: self.dwd,
            major_version: self.major_version,
        }
    }
}

/// What hv requires of every unit (see `Caps::check`).
pub open spec fn supported(caps: Caps) -> bool {
    &&& !caps.rwbf && !caps.cm
    &&& caps.major_version >= 2 || (caps.drd && caps.dwd)
    &&& caps.qi
    &&& bit(caps.sagaw, AW_4_LEVEL)
    &&& caps.mgaw >= 30
}

} // verus!
