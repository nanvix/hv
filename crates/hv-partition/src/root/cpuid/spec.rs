// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The hypervisor range, 4000_0000H to 4FFF_FFFFH. hv answers it with its discovery leaves, so
/// the root never sees the CPU's own, which belong to an outer hypervisor under nesting.
pub open spec fn hypervisor_leaf(leaf: u32) -> bool {
    0x4000_0000 <= leaf < 0x5000_0000
}

/// `value` with the bits of `mask` set if `on`, and clear otherwise.
pub open spec fn set_bits(value: u32, mask: u32, on: bool) -> u32 {
    if on {
        value | mask
    } else {
        value & !mask
    }
}

/// The bits of CPUID.01H:ECX that the root doesn't see.
pub open spec fn leaf1_ecx_hidden(c: Config) -> u32 {
    if c.hide_monitor {
        LEAF1_ECX_HIDDEN | MONITOR
    } else {
        LEAF1_ECX_HIDDEN
    }
}

/// The bits of CPUID.(EAX=07H,ECX=0):EBX and ECX that the root doesn't see.
pub open spec fn leaf7_ebx_hidden(c: Config) -> u32 {
    if c.invpcid {
        LEAF7_EBX_HIDDEN
    } else {
        LEAF7_EBX_HIDDEN | INVPCID
    }
}

pub open spec fn leaf7_ecx_hidden(c: Config) -> u32 {
    LEAF7_ECX_HIDDEN | (if c.user_wait {
        0
    } else {
        WAITPKG
    }) | (if c.rdtscp {
        0
    } else {
        RDPID
    })
}

/// The leaves that the root sees as zeros: the hypervisor range, which hv's discovery leaves
/// answer instead; MONITOR and MWAIT's leaf 05H where they're hidden; leaf 0DH's subleaves for
/// the XSAVE state components that it never sees (`HIDDEN_STATES`), as the CPU reports a state
/// that neither XCR0 nor IA32_XSS supports; and the leaves of hidden features: DCA's 09H, RDT's
/// 0FH and 10H, SGX's 12H, Processor Trace's 14H, PCONFIG's 1BH, architectural LBRs' 1CH, and
/// HRESET's 20H.
pub open spec fn zeroed(leaf: u32, subleaf: u32, c: Config) -> bool {
    ||| hypervisor_leaf(leaf)
    ||| leaf == 5 && c.hide_monitor
    ||| leaf == 0xd && subleaf < 32 && HIDDEN_STATES & (1u32 << subleaf) != 0
    ||| leaf == 9 || leaf == 0xf || leaf == 0x10 || leaf == 0x12 || leaf == 0x14 || leaf == 0x1b
    ||| leaf == 0x1c || leaf == 0x20
}

/// Whether leaf 0DH, subleaf `subleaf`, describes an IA32_XSS state component that the root
/// doesn't see: a supervisor state (ECX[0]) while it can't execute XSAVES. Like the CPU's, the
/// view is zeros for a component that neither XCR0 nor IA32_XSS supports.
pub open spec fn hidden_xss_state(leaf: u32, subleaf: u32, native: Regs, c: Config) -> bool {
    leaf == 0xd && subleaf >= 2 && native.ecx & 1 != 0 && !c.xsaves
}

/// The root's logical processors at topology level type `level_type` in this CPU's domain at
/// that level, or 0 to keep the CPU's count.
pub open spec fn topology_count(c: Config, level_type: u32) -> u16 {
    if 1 <= level_type <= 6 {
        c.topology[level_type - 1]
    } else {
        0
    }
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the root, on a CPU whose own results are
/// `native`, while the root's CR4 is `cr4`. It's the CPU's own results, except:
/// - VMX belongs to hv, and SMX's GETSEC raises #UD: the root sees neither. Nor does it see the
///   hypervisor bit, so that it behaves as on bare metal.
/// - Features that hv can't support: the debug store, whose BTS and PEBS records go to a linear
///   address that stays in effect while hv runs; SGX, since the root has no EPC; Intel
///   Processor Trace, whose output addresses are physical, so EPT wouldn't confine them, with its
///   state in IA32_XSS; PCONFIG, which reprograms memory-encryption keys; and FRED, since hv's
///   VMX model assumes FRED transitions are off.
/// - Features whose MSRs the root's MSR policy denies (`msr`), or that would load such MSRs:
///   silicon debug; direct cache access; hardware duty cycling, fast IA32_HWP_REQUEST access, and
///   the hardware feedback interface with Thread Director (leaf 06H's HFI enumeration too); RDT;
///   MPX, whose IA32_BNDCFGS no VM exit switches, with its XCR0 states; bus-lock detection (an
///   IA32_DEBUGCTL bit outside hv's mask); ENQCMD, which needs IA32_PASID; user interrupts; TSX
///   force-abort; architectural LBRs; HRESET; PPIN; Key Locker's IWKey backup; and the IA32_XSS
///   states of PASID, HDC, user interrupts, and architectural LBRs, whose XRSTORS would load
///   their MSRs.
/// - Instructions that would raise #UD in the root, because the backend doesn't enable them
///   (`Config`): RDTSCP and RDPID, INVPCID, XSAVES and XRSTORS (and the IA32_XSS states with
///   them), and WAITPKG. MONITOR and MWAIT, with their leaf 05H, where their exits are forced.
///   And instructions whose MSR exits hv doesn't model: RDMSRLIST and WRMSRLIST (MSRLIST), and
///   the immediate forms of RDMSR and WRMSRNS (MSR_IMM).
/// - IA32_ARCH_CAPABILITIES is always enumerated: hv emulates its reads, to report the x2APIC as
///   locked.
/// - OSXSAVE and OSPKE mirror the root's CR4, since `native` reflects hv's.
/// - Leaves 0BH and 1FH count the root's logical processors (`Config::topology`), and keep the
///   CPU's x2APIC ID, levels, and APIC-ID shifts.
/// - The `zeroed` leaves, the hypervisor range among them, are zeros, and so are the subleaves of
///   leaf 0DH for the IA32_XSS states that the root doesn't see (`hidden_xss_state`).
pub open spec fn view(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config) -> Regs {
    if zeroed(leaf, subleaf, c) || hidden_xss_state(leaf, subleaf, native, c) {
        Regs { eax: 0, ebx: 0, ecx: 0, edx: 0 }
    } else if leaf == 1 {
        Regs {
            ecx: set_bits(native.ecx & !leaf1_ecx_hidden(c), OSXSAVE, cr4 & CR4_OSXSAVE != 0),
            edx: native.edx & !DS,
            ..native
        }
    } else if leaf == 6 {
        Regs {
            eax: native.eax & !LEAF6_EAX_HIDDEN,
            ecx: native.ecx & !THREAD_DIRECTOR_CLASSES,
            edx: 0,
            ..native
        }
    } else if leaf == 7 && subleaf == 0 {
        Regs {
            ebx: native.ebx & !leaf7_ebx_hidden(c),
            ecx: set_bits(native.ecx & !leaf7_ecx_hidden(c), OSPKE, cr4 & CR4_PKE != 0),
            edx: (native.edx & !LEAF7_EDX_HIDDEN) | ARCH_CAPABILITIES,
            ..native
        }
    } else if leaf == 7 && subleaf == 1 {
        Regs {
            eax: native.eax & !LEAF7_1_EAX_HIDDEN,
            ebx: native.ebx & !PPIN,
            ecx: native.ecx & !MSR_IMM,
            ..native
        }
    } else if leaf == 0xd && subleaf == 0 {
        Regs { eax: native.eax & !XCR0_HIDDEN, ..native }
    } else if leaf == 0xd && subleaf == 1 {
        if c.xsaves {
            Regs { ecx: native.ecx & !XSS_HIDDEN, ..native }
        } else {
            Regs { eax: native.eax & !XSAVES, ecx: 0, edx: 0, ..native }
        }
    } else if leaf == 0x19 {
        Regs { ebx: native.ebx & !IWKEY_BACKUP, ..native }
    } else if (leaf == 0xb || leaf == 0x1f) && topology_count(c, (native.ecx >> 8) & 0xff) != 0 {
        Regs {
            ebx: (native.ebx & 0xffff_0000) | topology_count(c, (native.ecx >> 8) & 0xff) as u32,
            ..native
        }
    } else if leaf == 0x8000_0001 && !c.rdtscp {
        Regs { edx: native.edx & !RDTSCP, ..native }
    } else {
        native
    }
}

} // verus!
