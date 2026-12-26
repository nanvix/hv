// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What discovery reads into hwspec's `VmxCaps`, and what hv requires of it.

use hv_hwspec::bits::bit;
use hv_hwspec::vmx::caps::VmxCaps;
use vstd::prelude::*;

use super::*;

verus! {

impl View for Caps {
    type V = VmxCaps;

    open(crate) spec fn view(&self) -> VmxCaps {
        self.vmx
    }
}

impl Caps {
    /// Every `Caps` meets hv's requirements, and counts at least the key-ID bits that VM-entry
    /// checks do.
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        requirements_met(self.vmx) && self.vmx.tme_keyid_bits <= self.keyid_bits
    }

    /// How many of a physical address's top bits choose an encryption key (`keyid_bits`).
    pub open(crate) spec fn spec_keyid_bits(&self) -> u64 {
        self.keyid_bits
    }

    /// Whether the processor enumerates PSCHANGE_MC_NO (`pschange_mc_no`).
    pub open(crate) spec fn spec_pschange_mc_no(&self) -> bool {
        self.pschange_mc_no
    }

    /// Whether a child's large page may be a single 2 MiB EPT leaf on the processor: EPT supports
    /// 2-MByte pages there (IA32_VMX_EPT_VPID_CAP[16], A.10), without which such a leaf is an EPT
    /// misconfiguration, and the processor enumerates PSCHANGE_MC_NO (iTLB multihit).
    pub open(crate) spec fn spec_large_leaf(&self) -> bool {
        bit(self.vmx.ept_vpid_cap, 16) && self.pschange_mc_no
    }

    /// Another hypervisor runs hv (`hypervisor`).
    pub open(crate) spec fn spec_hypervisor(&self) -> bool {
        self.hypervisor
    }
}

impl LargeLeaves {
    /// What `Caps::large_leaf` said for each CPU that `add` added, in order.
    pub open(crate) spec fn seen(&self) -> Seq<bool> {
        self.seen@
    }

    /// `allowed` tells whether every CPU added allows 2 MiB leaves for children.
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        self.all == every(self.seen@)
    }
}

/// Whether every element of `s` holds.
pub open spec fn every(s: Seq<bool>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i]
}

/// Whether the processor that `raw` was read on enumerates PSCHANGE_MC_NO, bit 6 of
/// IA32_ARCH_CAPABILITIES: changing a page's size in the paging structures can't lead to a machine
/// check (iTLB multihit). A processor whose CPUID doesn't enumerate the MSR (bit 29 of
/// CPUID.(EAX=07H,ECX=0):EDX) doesn't.
pub open spec fn pschange_mc_no(raw: Raw) -> bool {
    bit(raw.cpuid_7_edx as u64, 29) && bit(raw.arch_capabilities, 6)
}

/// Whether the processor that `raw` was read on reports that a hypervisor runs the software on
/// it (CPUID.01H:ECX[31]), so that its VMX is another hypervisor's nested VMX.
pub open spec fn hypervisor(raw: Raw) -> bool {
    bit(raw.cpuid_1_ecx as u64, 31)
}

/// How many of a physical address's top bits choose an encryption key on the processor that `raw`
/// was read on, where firmware turned on multi-key total memory encryption (TME-MK). Where CPUID
/// gives physical addresses m bits, bits m-1:m-k are the key ID, and only the bits below them
/// address memory (SDM Vol. 3C §35.2), so every frame has 2^k addresses. Nobody has to program a
/// key for that: until then, each key ID encrypts as key ID 0 does (SDM Vol. 2B, PCONFIG). k is
/// IA32_TME_ACTIVATE[35:32] where TME is configured (bit 0), which also locks the MSR until a
/// reset; where it isn't, there's no key ID, and the root can't turn one on, since its writes of the
/// MSR raise #GP. Bits 39:36 are how many of the k TDX reserves, which the SDM says are never more.
/// The larger of the two counts here, so that it's never less than `VmxCaps::tme_keyid_bits`,
/// whatever the MSR reads.
pub open spec fn keyid_bits(raw: Raw) -> u64 {
    if bit(raw.tme_activate, 0) {
        let (all, tdx) = ((raw.tme_activate >> 32) & 0xf, (raw.tme_activate >> 36) & 0xf);
        if tdx <= all {
            all
        } else {
            tdx
        }
    } else {
        0
    }
}

/// The `VmxCaps` that discovery fills from `raw`: the TRUE control-capability MSRs where
/// IA32_VMX_BASIC[55] is 1, the CPUID fields that the `VmxCaps` fields name, the key-ID bits that
/// TDX reserves (IA32_TME_ACTIVATE[39:36]) where TME is configured (bit 0), and the conservative
/// IA32_DEBUGCTL set: LBR and BTF, with the freezes that the processor took when hv tried them.
pub open spec fn vmx_caps(raw: Raw) -> VmxCaps {
    let controls = if bit(raw.basic, 55) {
        raw.true_controls
    } else {
        raw.controls
    };
    let widths = raw.cpuid_80000008_eax as u64;
    VmxCaps {
        basic: raw.basic,
        pinbased: controls.pinbased,
        procbased: controls.procbased,
        procbased2: raw.procbased2,
        exit: controls.exit,
        entry: controls.entry,
        misc: raw.misc,
        cr0_fixed0: raw.cr0_fixed0,
        cr0_fixed1: raw.cr0_fixed1,
        cr4_fixed0: raw.cr4_fixed0,
        cr4_fixed1: raw.cr4_fixed1,
        ept_vpid_cap: raw.ept_vpid_cap,
        maxphyaddr: widths & 0xff,
        tme_keyid_bits: if bit(raw.tme_activate, 0) {
            (raw.tme_activate >> 36) & 0xf
        } else {
            0
        },
        linear_width: (widths >> 8) & 0xff,
        nx: bit(raw.cpuid_80000001_edx as u64, 20),
        lam: bit(raw.cpuid_7_1_eax as u64, 26),
        sgx: bit(raw.cpuid_7_ebx as u64, 2),
        rtm: bit(raw.cpuid_7_ebx as u64, 11),
        debugctl_supported: DEBUGCTL_SUPPORTED | (raw.debugctl_freezes & DEBUGCTL_FREEZES),
    }
}

/// Capabilities `c` with `bits` as the IA32_DEBUGCTL bits that VM-entry checks take.
pub open spec fn with_debugctl(c: VmxCaps, bits: u64) -> VmxCaps {
    VmxCaps { debugctl_supported: bits, ..c }
}

/// Capabilities `c` with only the IA32_DEBUGCTL bits in `shared` (`Caps::narrow_debugctl`).
pub open spec fn narrowed(c: VmxCaps, shared: u64) -> VmxCaps {
    with_debugctl(c, c.debugctl_supported & shared)
}

/// Whether control-capability MSR `msr` allows every control in `used` to be 1, and forces on
/// (its allowed 0-settings, bits 31:0) only controls in `forceable` that it allows to be 1 (A.3
/// to A.5). Then the forced controls plus any of `used` make an allowed setting
/// (`proofs::lemma_controls_allowed`).
pub open spec fn controls_ok(msr: u64, used: u64, forceable: u64) -> bool {
    let forced = msr & 0xffff_ffff;
    let allowed = msr >> 32;
    used & !allowed == 0 && forced & !allowed == 0 && forced & !forceable == 0
}

/// Whether IA32_VMX_BASIC reports VMCS regions that hv can use (A.1): at most 4 KBytes (bits
/// 44:32), not limited to 32-bit physical addresses (bit 48), and accessed write-back (bits 53:50
/// hold 6).
pub open spec fn vmcs_ok(basic: u64) -> bool {
    (basic >> 32) & 0x1fff <= 0x1000 && !bit(basic, 48) && (basic >> 50) & 0xf == 6
}

/// Whether the address widths are ones that hv supports: a linear-address width of 48 or 57
/// bits, and a MAXPHYADDR of at most 52 bits that the key-ID bits that TDX reserves leave nonzero.
pub open spec fn widths_ok(c: VmxCaps) -> bool {
    &&& c.tme_keyid_bits < c.maxphyaddr <= 52
    &&& c.linear_width == 48 || c.linear_width == 57
}

/// Whether the bits that VMX operation fixes in CR0 and CR4 let a guest run in real mode, as
/// RESET, INIT, and a new VP start one, and switch modes by MOV to CR0 and LMSW (A.7, A.8):
/// IA32_VMX_CR0_FIXED0 fixes to 1 no bit but PE and PG, which unrestricted guest frees, and NE and
/// ET, and IA32_VMX_CR0_FIXED1 lets NE, ET, MP, EM, TS, WP, and AM be 1; IA32_VMX_CR4_FIXED0 fixes
/// to 1 no bit but VMXE, and IA32_VMX_CR4_FIXED1 lets VMXE and MCE be 1.
pub open spec fn fixed_ok(c: VmxCaps) -> bool {
    &&& c.cr0_fixed0 & !CR0_FIXABLE == 0
    &&& c.cr0_fixed1 & (CR0_REAL | CR0_WRITABLE) == CR0_REAL | CR0_WRITABLE
    &&& c.cr4_fixed0 & !CR4_FIXABLE == 0 && c.cr4_fixed1 & CR4_REAL == CR4_REAL
}

/// Whether a processor with capabilities `c` has everything hv needs from VMX.
pub open spec fn requirements_met(c: VmxCaps) -> bool {
    &&& vmcs_ok(c.basic)
    &&& controls_ok(c.pinbased, PIN_USED, PIN_FORCEABLE)
    &&& controls_ok(c.procbased, PROC_USED, PROC_FORCEABLE)
    &&& controls_ok(c.procbased2, PROC2_USED, PROC2_USED)
    &&& controls_ok(c.exit, EXIT_USED, EXIT_FORCEABLE)
    &&& controls_ok(c.entry, ENTRY_USED, ENTRY_FORCEABLE)
    &&& c.ept_vpid_cap & EPT_VPID_USED == EPT_VPID_USED
    &&& bit(c.misc, 5)
    &&& widths_ok(c)
    &&& fixed_ok(c)
    &&& c.debugctl_supported & !(DEBUGCTL_SUPPORTED | DEBUGCTL_FREEZES) == 0
}

/// Whether hv can run on the processor that `raw` was read on: it has VMX and everything that hv
/// needs from it, and its key IDs, if it has any, leave at least 36 of a physical address's bits,
/// the least that a child's EPT takes (hv-ept's `Child::new`).
pub open spec fn supported(raw: Raw) -> bool {
    &&& bit(raw.cpuid_1_ecx as u64, 5)
    &&& requirements_met(vmx_caps(raw))
    &&& keyid_bits(raw) == 0 || keyid_bits(raw) + 36 <= vmx_caps(raw).maxphyaddr
}

} // verus!
