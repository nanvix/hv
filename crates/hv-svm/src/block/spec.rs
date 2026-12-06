// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's view of the SVM control block's registers.

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::view::spec::attributes;
use crate::vmcb::{Save, Segment, Vmcb};

use super::Block;

verus! {

impl Block {
    /// The permission reaches the VMCB, which holds a value.
    #[verifier::type_invariant]
    pub(super) open spec fn inv(self) -> bool {
        self.perm@.ptr() == self.vmcb && self.perm@.is_init()
    }

    /// The VMCB's physical address, which names it to the processor.
    pub open(super) spec fn spec_pa(&self) -> u64 {
        self.pa
    }

    /// The VMCB, as the block's permission holds it.
    pub open(super) spec fn page(&self) -> Vmcb {
        self.perm@.value()
    }

    /// The registers that the block holds beside the VMCB are 0.
    pub open(super) spec fn beside_clear(&self) -> bool {
        &&& forall|i: int| 0 <= i < 16 ==> self.gprs[i] == 0
        &&& forall|i: int| 0 <= i < 4 ==> self.dr[i] == 0
        &&& forall|i: int| 0 <= i < 8 ==> self.reserved[i] == 0
        &&& self.debugctl == 0 && self.pending_debug == 0
        &&& self.sysenter_cs_high == 0 && self.sysenter_esp_high == 0 && self.sysenter_eip_high == 0
    }

    /// Guest register `r`, for a well-formed `r`. RAX, RSP, CR2, DR6, DR7, the other control
    /// registers, RIP, RFLAGS, IA32_EFER, IA32_PAT, the segments, and the descriptor tables are the
    /// VMCB's, but for each segment's attribute bits 11:8, which the block holds, and SS's DPL,
    /// which is the VMCB's CPL. The other general registers, DR0 to DR3, IA32_DEBUGCTL, and the
    /// pending debug exceptions are the block's. The SYSENTER MSRs join the VMCB's low bits and the
    /// block's high ones.
    pub open(super) spec fn reg_view(&self, r: Reg) -> u64 {
        let s = self.page().save;
        match r {
            Reg::Gpr(n) => if n == 0 {
                s.rax
            } else if n == 4 {
                s.rsp
            } else if n < 16 {
                self.gprs[n as int]
            } else {
                0
            },
            Reg::Rip => s.rip,
            Reg::Rflags => s.rflags,
            Reg::Cr0 => s.cr0,
            Reg::Cr2 => s.cr2,
            Reg::Cr3 => s.cr3,
            Reg::Cr4 => s.cr4,
            Reg::Dr(n) => if n < 4 {
                self.dr[n as int]
            } else {
                0
            },
            Reg::Dr6 => s.dr6,
            Reg::Dr7 => s.dr7,
            Reg::PendingDebug => (self.pending_debug & 0x1f) as u64,
            Reg::Efer => s.efer,
            Reg::Pat => s.g_pat,
            Reg::DebugCtl => self.debugctl,
            Reg::SysenterCs => cs_joined(self.sysenter_cs_high as u64, s.sysenter_cs),
            Reg::SysenterEsp => joined(self.sysenter_esp_high as u64, s.sysenter_esp),
            Reg::SysenterEip => joined(self.sysenter_eip_high as u64, s.sysenter_eip),
            Reg::Selector(n) => segment(s, n).selector as u64,
            Reg::Base(n) => segment(s, n).base,
            Reg::Limit(n) => segment(s, n).limit as u64,
            Reg::Attributes(n) => segment_attributes(s, n, self.reserved[number(n)] as u64),
            Reg::GdtrBase => s.gdtr.base,
            Reg::GdtrLimit => (s.gdtr.limit & 0xffff) as u64,
            Reg::IdtrBase => s.idtr.base,
            Reg::IdtrLimit => (s.idtr.limit & 0xffff) as u64,
        }
    }
}

/// SYSENTER_CS from its bits 31:16, `high`, and the VMCB's field, `low`, whose bits 15:0 the
/// processor holds.
pub open spec fn cs_joined(high: u64, low: u64) -> u64 {
    (high << 16) | (low & 0xffff)
}

/// SYSENTER_ESP or SYSENTER_EIP from its bits 63:32, `high`, and the VMCB's field, `low`, whose
/// bits 31:0 the processor holds.
pub open spec fn joined(high: u64, low: u64) -> u64 {
    (high << 32) | (low & 0xffff_ffff)
}

/// The number of segment register `n`, in the VMCB's order.
pub open spec fn number(n: Name) -> int {
    match n {
        Name::Es => 0,
        Name::Cs => 1,
        Name::Ss => 2,
        Name::Ds => 3,
        Name::Fs => 4,
        Name::Gs => 5,
        Name::Ldtr => 6,
        Name::Tr => 7,
    }
}

/// Segment register `n` of state-save area `s`.
pub open spec fn segment(s: Save, n: Name) -> Segment {
    match n {
        Name::Es => s.es,
        Name::Cs => s.cs,
        Name::Ss => s.ss,
        Name::Ds => s.ds,
        Name::Fs => s.fs,
        Name::Gs => s.gs,
        Name::Ldtr => s.ldtr,
        Name::Tr => s.tr,
    }
}

/// Attributes `a` with DPL (bits 6:5) `cpl`.
pub open spec fn with_dpl(a: u64, cpl: u64) -> u64 {
    (a & !0x60u64) | ((cpl & 3) << 5)
}

/// The attributes in hv-virt's view of segment register `n` of `s`, with bits 11:8 `r`: SS's DPL
/// is the CPL, which the processor reads instead of it (§15.5.1).
pub open spec fn segment_attributes(s: Save, n: Name, r: u64) -> u64 {
    if n == Name::Ss {
        with_dpl(attributes(s.ss.attributes as u64, r), s.cpl as u64)
    } else {
        attributes(segment(s, n).attributes as u64, r)
    }
}

} // verus!
