// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest-state area (SDM Vol. 3C §27.4) and the VM-entry checks on it (§29.3.1).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::caps::*;
#[cfg(verus_only)]
use crate::vmx::controls::*;
#[cfg(verus_only)]
use crate::vmx::host::*;

verus! {

/// A segment register in the guest-state area (§27.4.1).
pub struct Segment {
    pub selector: u16,
    pub base: u64,
    pub limit: u32,
    /// The access rights (Table 27-2).
    pub access_rights: u32,
}

impl Segment {
    /// The segment type: access-rights bits 3:0.
    pub open spec fn kind(self) -> u64 {
        bits(self.access_rights as u64, 3, 0)
    }

    /// S (bit 4): 1 for a code or data segment, 0 for a system segment.
    pub open spec fn s(self) -> bool {
        bit(self.access_rights as u64, 4)
    }

    /// DPL (bits 6:5).
    pub open spec fn dpl(self) -> u64 {
        bits(self.access_rights as u64, 6, 5)
    }

    /// P (bit 7).
    pub open spec fn present(self) -> bool {
        bit(self.access_rights as u64, 7)
    }

    /// L (bit 13): a 64-bit code segment.
    pub open spec fn l(self) -> bool {
        bit(self.access_rights as u64, 13)
    }

    /// D/B (bit 14).
    pub open spec fn db(self) -> bool {
        bit(self.access_rights as u64, 14)
    }

    /// G (bit 15).
    pub open spec fn g(self) -> bool {
        bit(self.access_rights as u64, 15)
    }

    /// Whether the register is usable: the unusable bit (bit 16) is 0.
    pub open spec fn usable(self) -> bool {
        !bit(self.access_rights as u64, 16)
    }

    /// The RPL: selector bits 1:0.
    pub open spec fn rpl(self) -> u64 {
        (self.selector & 3) as u64
    }

    /// The TI flag: selector bit 2.
    pub open spec fn ti(self) -> bool {
        self.selector & 4 != 0
    }

    /// Whether G is consistent with the limit: 0 if any of limit bits 11:0 is 0, and 1 if any
    /// of limit bits 31:20 is 1.
    pub open spec fn granularity_ok(self) -> bool {
        (self.limit & 0xfff != 0xfff ==> !self.g()) && (self.limit >> 20 != 0 ==> self.g())
    }

    /// Whether the reserved access-rights bits 11:8 and 31:17 are 0.
    pub open spec fn reserved_clear(self) -> bool {
        self.access_rights as u64 & (mask(11, 8) | mask(31, 17)) == 0
    }
}

/// The guest-state fields that VM-entry checks read: what VM entries load and VM exits save
/// (§27.4).
pub struct VmcsGuest {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub dr7: u64,
    pub rip: u64,
    pub rflags: u64,
    pub es: Segment,
    pub cs: Segment,
    pub ss: Segment,
    pub ds: Segment,
    pub fs: Segment,
    pub gs: Segment,
    pub ldtr: Segment,
    pub tr: Segment,
    pub gdtr_base: u64,
    pub gdtr_limit: u32,
    pub idtr_base: u64,
    pub idtr_limit: u32,
    pub debugctl: u64,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub pat: u64,
    pub efer: u64,
    /// The activity state: 0 active, 1 HLT, 2 shutdown, or 3 wait-for-SIPI (§27.4.2).
    pub activity: u32,
    /// The interruptibility state (Table 27-3).
    pub interruptibility: u32,
    /// The pending debug exceptions (Table 27-4).
    pub pending_debug: u64,
    pub link_pointer: u64,
    /// The PDPTEs that PAE paging uses with EPT (§27.4.2).
    pub pdpte0: u64,
    pub pdpte1: u64,
    pub pdpte2: u64,
    pub pdpte3: u64,
}

/// Whether the guest state is within the model: FRED transitions are off (CR4 bit 32), and the
/// VMCS link pointer is FFFFFFFF_FFFFFFFFH, so that no shadow VMCS is linked.
pub open spec fn guest_modeled(g: VmcsGuest) -> bool {
    !bit(g.cr4, 32) && g.link_pointer == u64::MAX
}

/// Whether the guest control registers, debug registers, and MSRs pass the checks of
/// §29.3.1.1 that apply to the modeled controls. With EPT, CR3 holds a guest-physical address,
/// which TME doesn't narrow.
pub open spec fn guest_control_registers_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    let unchecked = CR0_NW_CD | if c.unrestricted_guest() {
        0x8000_0001u64
    } else {
        0
    };
    &&& cr0_fixed_ok(caps, g.cr0, unchecked) && (bit(g.cr0, 31) ==> bit(g.cr0, 0))
    &&& cr4_fixed_ok(caps, g.cr4) && (bit(g.cr4, 23) ==> bit(g.cr0, 16))
    &&& c.load_debug_controls() ==> g.debugctl & !caps.debugctl_supported == 0 && g.dr7 >> 32 == 0
    &&& c.ia32e_guest() ==> bit(g.cr0, 31) && bit(g.cr4, 5)
    &&& !c.ia32e_guest() ==> !bit(g.cr4, 17)
    &&& cr3_ok(caps, g.cr3, caps.maxphyaddr)
    &&& canonical(caps, g.sysenter_esp) && canonical(caps, g.sysenter_eip)
    &&& c.entry_load_pat() ==> pat_ok(g.pat)
    &&& c.entry_load_efer() ==> {
        &&& efer_ok(caps, g.efer) && bit(g.efer, 10) == c.ia32e_guest()
        &&& bit(g.cr0, 31) ==> bit(g.efer, 10) == bit(g.efer, 8)
    }
}

/// Whether the guest RIP and RFLAGS pass the checks of §29.3.1.4. In 64-bit mode, RIP needs
/// identical bits 63:N, where N is the linear-address width, but needn't be canonical.
pub open spec fn guest_rip_rflags_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    let high = g.rip >> caps.linear_width;
    &&& if c.ia32e_guest() && g.cs.l() {
        high == 0 || high == u64::MAX >> caps.linear_width
    } else {
        g.rip >> 32 == 0
    }
    &&& g.rflags & (mask(63, 22) | 0x8028) == 0 && bit(g.rflags, 1)
    &&& (c.ia32e_guest() || !bit(g.cr0, 0)) ==> !bit(g.rflags, 17)
    &&& c.injects(0) ==> bit(g.rflags, 9)
}

} // verus!
