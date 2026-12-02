// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The host-state area (SDM Vol. 3C §27.5) and the VM-entry checks on it (§29.2.2 to §29.2.4).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::caps::*;
#[cfg(verus_only)]
use crate::vmx::controls::*;

verus! {

/// The host-state fields that VM-entry checks read: what VM exits load (§27.5).
pub struct VmcsHost {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub rip: u64,
    pub cs: u16,
    pub ss: u16,
    pub ds: u16,
    pub es: u16,
    pub fs: u16,
    pub gs: u16,
    pub tr: u16,
    pub fs_base: u64,
    pub gs_base: u64,
    pub tr_base: u64,
    pub gdtr_base: u64,
    pub idtr_base: u64,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub pat: u64,
    pub efer: u64,
}

/// CR0.NW (bit 29) and CR0.CD (bit 30), which VM entries don't check because VM transitions
/// don't change them (§29.2.2, §29.3.1.1).
pub spec const CR0_NW_CD: u64 = 0x6000_0000;

/// Whether the host control registers and MSRs pass the checks of §29.2.2 that apply to the
/// modeled controls.
pub open spec fn host_control_registers_ok(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    &&& cr0_fixed_ok(caps, h.cr0, CR0_NW_CD) && cr4_fixed_ok(caps, h.cr4)
    &&& bit(h.cr4, 23) ==> bit(h.cr0, 16)
    &&& cr3_ok(caps, h.cr3, phys_width(caps))
    &&& canonical(caps, h.sysenter_esp) && canonical(caps, h.sysenter_eip)
    &&& c.exit_load_pat() ==> pat_ok(h.pat)
    &&& c.exit_load_efer() ==> {
        &&& efer_ok(caps, h.efer)
        &&& bit(h.efer, 10) == c.host_64() && bit(h.efer, 8) == c.host_64()
    }
}

/// Whether a host selector has RPL (bits 1:0) and TI (bit 2) clear (§29.2.3).
pub open spec fn host_selector_ok(selector: u16) -> bool {
    selector & 7 == 0
}

/// Whether the host segment and descriptor-table registers pass the checks of §29.2.3.
pub open spec fn host_segments_ok(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    &&& host_selector_ok(h.cs) && host_selector_ok(h.ss) && host_selector_ok(h.ds)
    &&& host_selector_ok(h.es) && host_selector_ok(h.fs) && host_selector_ok(h.gs)
    &&& host_selector_ok(h.tr)
    &&& h.cs != 0 && h.tr != 0 && (!c.host_64() ==> h.ss != 0)
    &&& canonical(caps, h.fs_base) && canonical(caps, h.gs_base) && canonical(caps, h.tr_base)
    &&& canonical(caps, h.gdtr_base) && canonical(caps, h.idtr_base)
}

/// Whether the host RIP field is canonical for the paging mode that the host CR4 field selects:
/// 57-bit canonical if CR4.LA57 (bit 12) is set, and 48-bit canonical otherwise (SDM Vol. 3A
/// §4.5). §29.2.4 asks for "a canonical address"; the VM exit loads RIP under that CR4, and
/// loads of RIP check canonicality for the current paging mode (§4.5.2). So, unlike the other
/// host addresses, RIP isn't checked against the widest linear address, as KVM's checks of a
/// nested hypervisor's VM entries also assume.
pub open spec fn host_rip_canonical(h: VmcsHost) -> bool {
    let width: u64 = if bit(h.cr4, 12) {
        57
    } else {
        48
    };
    let high = h.rip >> (width - 1) as u64;
    high == 0 || high == u64::MAX >> (width - 1) as u64
}

/// Whether the controls and the host state pass the checks of §29.2.4 for a VM entry from
/// IA-32e mode, as hv's are: the next VM exit returns to 64-bit mode, with CR4.PAE set and a
/// RIP that is canonical for the host's paging mode.
pub open spec fn host_address_space_ok(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    c.host_64() && bit(h.cr4, 5) && host_rip_canonical(h)
}

/// Whether the host-state area passes the checks of §29.2.2 to §29.2.4.
pub open spec fn host_state_ok(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    &&& host_control_registers_ok(caps, c, h)
    &&& host_segments_ok(caps, c, h)
    &&& host_address_space_ok(caps, c, h)
}

} // verus!
