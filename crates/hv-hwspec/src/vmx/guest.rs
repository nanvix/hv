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

/// Whether a segment register holds what virtual-8086 mode requires of CS, SS, DS, ES, FS,
/// and GS: base = selector * 16, limit FFFFH, and access rights 000000F3H (§29.3.1.2).
pub open spec fn v86_segment_ok(s: Segment) -> bool {
    s.base == (s.selector as u64) << 4 && s.limit == 0xffff && s.access_rights == 0xf3
}

/// Whether CS passes the access-rights checks outside virtual-8086 mode (§29.3.1.2). Type 3,
/// a read/write accessed data segment, needs "unrestricted guest".
pub open spec fn cs_ok(c: VmcsControls, g: VmcsGuest) -> bool {
    let t = g.cs.kind();
    &&& t == 9 || t == 11 || t == 13 || t == 15 || (t == 3 && c.unrestricted_guest())
    &&& g.cs.s() && g.cs.present() && g.cs.reserved_clear() && g.cs.granularity_ok()
    &&& t == 3 ==> g.cs.dpl() == 0
    &&& (t == 9 || t == 11) ==> g.cs.dpl() == g.ss.dpl()
    &&& (t == 13 || t == 15) ==> g.cs.dpl() <= g.ss.dpl()
    &&& c.ia32e_guest() && g.cs.l() ==> !g.cs.db()
}

/// Whether SS passes the access-rights checks outside virtual-8086 mode (§29.3.1.2).
pub open spec fn ss_ok(c: VmcsControls, g: VmcsGuest) -> bool {
    &&& !c.unrestricted_guest() ==> g.ss.dpl() == g.ss.rpl()
    &&& (g.cs.kind() == 3 || !bit(g.cr0, 0)) ==> g.ss.dpl() == 0
    &&& g.ss.usable() ==> {
        &&& g.ss.kind() == 3 || g.ss.kind() == 7
        &&& g.ss.s() && g.ss.present() && g.ss.reserved_clear() && g.ss.granularity_ok()
    }
}

/// Whether DS, ES, FS, or GS passes the access-rights checks outside virtual-8086 mode, which
/// apply if it's usable (§29.3.1.2).
pub open spec fn data_segment_ok(c: VmcsControls, s: Segment) -> bool {
    s.usable() ==> {
        &&& bit(s.kind(), 0) && (bit(s.kind(), 3) ==> bit(s.kind(), 1))
        &&& s.s() && s.present() && s.reserved_clear() && s.granularity_ok()
        &&& !c.unrestricted_guest() && s.kind() <= 11 ==> s.dpl() >= s.rpl()
    }
}

/// Whether TR passes the access-rights checks: a busy TSS, 64-bit in IA-32e mode (§29.3.1.2).
pub open spec fn tr_ok(c: VmcsControls, tr: Segment) -> bool {
    &&& if c.ia32e_guest() {
        tr.kind() == 11
    } else {
        tr.kind() == 3 || tr.kind() == 11
    }
    &&& !tr.s() && tr.present() && tr.usable() && tr.reserved_clear() && tr.granularity_ok()
}

/// Whether LDTR passes the access-rights checks, which apply if it's usable (§29.3.1.2).
pub open spec fn ldtr_ok(ldtr: Segment) -> bool {
    ldtr.usable() ==> {
        &&& ldtr.kind() == 2 && !ldtr.s() && ldtr.present()
        &&& ldtr.reserved_clear() && ldtr.granularity_ok()
    }
}

/// Whether the guest segment and descriptor-table registers pass the checks of §29.3.1.2 and
/// §29.3.1.3. The guest is in virtual-8086 mode if RFLAGS.VM (bit 17) is 1.
pub open spec fn guest_segments_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    let v86 = bit(g.rflags, 17);
    &&& !g.tr.ti() && (g.ldtr.usable() ==> !g.ldtr.ti())
    &&& !v86 && !c.unrestricted_guest() ==> g.ss.rpl() == g.cs.rpl()
    &&& canonical(caps, g.tr.base) && canonical(caps, g.fs.base) && canonical(caps, g.gs.base)
    &&& g.ldtr.usable() ==> canonical(caps, g.ldtr.base)
    &&& g.cs.base >> 32 == 0 && (g.ss.usable() ==> g.ss.base >> 32 == 0)
    &&& (g.ds.usable() ==> g.ds.base >> 32 == 0) && (g.es.usable() ==> g.es.base >> 32 == 0)
    &&& if v86 {
        &&& v86_segment_ok(g.cs) && v86_segment_ok(g.ss) && v86_segment_ok(g.ds)
        &&& v86_segment_ok(g.es) && v86_segment_ok(g.fs) && v86_segment_ok(g.gs)
    } else {
        &&& cs_ok(c, g) && ss_ok(c, g) && data_segment_ok(c, g.ds)
        &&& data_segment_ok(c, g.es) && data_segment_ok(c, g.fs) && data_segment_ok(c, g.gs)
    }
    &&& tr_ok(c, g.tr) && ldtr_ok(g.ldtr)
    &&& canonical(caps, g.gdtr_base) && canonical(caps, g.idtr_base)
    &&& g.gdtr_limit >> 16 == 0 && g.idtr_limit >> 16 == 0
}

/// Whether activity state `activity` allows injecting an event of type `kind` with `vector`
/// (§29.3.1.5): any event when active; external interrupts, NMIs, debug and machine-check
/// exceptions, and pending MTF VM exits in the HLT state; NMIs and machine-check exceptions in
/// the shutdown state; and none in the wait-for-SIPI state.
pub open spec fn injection_allowed(activity: u32, kind: u64, vector: u64) -> bool {
    ||| activity == 0
    ||| activity == 1 && (kind == 0 || kind == 2 || (kind == 3 && (vector == 1 || vector == 18))
        || (kind == 7 && vector == 0))
    ||| activity == 2 && (kind == 2 || (kind == 3 && vector == 18))
}

/// Whether the activity state, the interruptibility state, and the pending debug exceptions
/// pass the checks of §29.3.1.5, for a VM entry from outside SMM.
pub open spec fn guest_non_register_state_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    let e = c.event as u64;
    let kind = bits(e, 10, 8);
    let intr = g.interruptibility as u64;
    let sti = bit(intr, 0);
    let mov_ss = bit(intr, 1);
    let pending = g.pending_debug;
    &&& g.activity == 0 || (g.activity <= 3 && bit(caps.misc, (5 + g.activity) as u64))
    &&& g.activity == 1 ==> g.ss.dpl() == 0
    &&& sti || mov_ss ==> g.activity == 0
    &&& bit(e, 31) ==> injection_allowed(g.activity, kind, bits(e, 7, 0))
    &&& intr >> 5 == 0 && !(sti && mov_ss) && (sti ==> bit(g.rflags, 9))
    &&& bit(e, 31) && (kind == 0 || kind == 2) ==> !sti && !mov_ss
    &&& !bit(intr, 2)
    &&& c.virtual_nmis() && c.injects(2) ==> !bit(intr, 3)
    &&& bit(intr, 4) ==> !mov_ss && caps.sgx
    &&& pending & (mask(11, 4) | 0xa000 | mask(63, 17)) == 0
    &&& sti || mov_ss || g.activity == 1 ==> bit(pending, 14) == (bit(g.rflags, 8) && !bit(
        g.debugctl,
        1,
    ))
    &&& bit(pending, 16) ==> {
        &&& pending & (mask(11, 0) | mask(15, 13) | mask(63, 17)) == 0 && bit(pending, 12)
        &&& caps.rtm && !mov_ss
    }
}

/// Whether a PAE PDPTE that is present sets no reserved bit: bits 2:1, bits 8:5, and bits
/// 63:MAXPHYADDR (SDM Vol. 3A §5.4.1). With EPT, a PDPTE holds a guest-physical address, which
/// TME doesn't narrow.
pub open spec fn pdpte_ok(caps: VmxCaps, pdpte: u64) -> bool {
    bit(pdpte, 0) ==> pdpte & (mask(2, 1) | mask(8, 5)) == 0 && pdpte >> caps.maxphyaddr == 0
}

/// Whether the PDPTE fields pass the checks of §29.3.1.6: with EPT, a VM entry to a guest that
/// uses PAE paging checks them as MOV to CR3 does.
pub open spec fn guest_pdptes_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    bit(g.cr0, 31) && bit(g.cr4, 5) && !c.ia32e_guest() ==> {
        &&& pdpte_ok(caps, g.pdpte0) && pdpte_ok(caps, g.pdpte1)
        &&& pdpte_ok(caps, g.pdpte2) && pdpte_ok(caps, g.pdpte3)
    }
}

/// Whether the guest-state area passes the checks of §29.3.1.
pub open spec fn guest_state_ok(caps: VmxCaps, c: VmcsControls, g: VmcsGuest) -> bool {
    &&& guest_control_registers_ok(caps, c, g)
    &&& guest_segments_ok(caps, c, g)
    &&& guest_rip_rflags_ok(caps, c, g)
    &&& guest_non_register_state_ok(caps, c, g)
    &&& guest_pdptes_ok(caps, c, g)
}

} // verus!
