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

/// `n`, but at most `max`.
pub open spec fn at_most(n: u32, max: u32) -> u32 {
    if n <= max {
        n
    } else {
        max
    }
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
    LEAF1_ECX_HIDDEN | (if c.hide_monitor {
        MONITOR
    } else {
        0
    }) | (if c.hide_tsc_msrs {
        TSC_DEADLINE
    } else {
        0
    })
}

/// The bits of CPUID.(EAX=07H,ECX=0):EBX and ECX that the root doesn't see.
pub open spec fn leaf7_ebx_hidden(c: Config) -> u32 {
    LEAF7_EBX_HIDDEN | (if c.invpcid {
        0
    } else {
        INVPCID
    }) | (if c.hide_tsc_msrs {
        TSC_ADJUST
    } else {
        0
    }) | (if c.hide_rdseed {
        RDSEED
    } else {
        0
    })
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
    }) | (if c.hide_cet {
        CET_SS
    } else {
        0
    })
}

/// The bits of CPUID.(EAX=07H,ECX=0):EDX that the root doesn't see.
pub open spec fn leaf7_edx_hidden(c: Config) -> u32 {
    LEAF7_EDX_HIDDEN | (if c.hide_cet {
        CET_IBT
    } else {
        0
    })
}

/// The bits of CPUID.(EAX=07H,ECX=1):EDX that the root doesn't see.
pub open spec fn leaf7_1_edx_hidden(c: Config) -> u32 {
    LEAF7_1_EDX_HIDDEN | (if c.hide_cet {
        CET_SSS
    } else {
        0
    }) | (if c.hide_monitor {
        MWAIT
    } else {
        0
    })
}

/// CPUID.80000008H:EAX as the root sees it: the CPU's, but with at most `ADDRESS_BITS` physical-
/// address bits (bits 7:0) where `c` caps them.
pub open spec fn address_sizes(eax: u32, c: Config) -> u32 {
    if c.cap_addresses && eax & 0xff > ADDRESS_BITS {
        (eax & !0xff) | ADDRESS_BITS
    } else {
        eax
    }
}

/// The IA32_XSS states that the root may see: all of `XSS_VISIBLE`, or those but CET's where CET
/// is hidden.
pub open spec fn xss_visible(c: Config) -> u32 {
    if c.hide_cet {
        XSS_VISIBLE & !XSS_CET
    } else {
        XSS_VISIBLE
    }
}

/// The XSAVE state components that the root sees: XCR0's visible ones, and IA32_XSS's if it can
/// execute XSAVES.
pub open spec fn visible_states(c: Config) -> u32 {
    if c.xsaves {
        XCR0_VISIBLE | xss_visible(c)
    } else {
        XCR0_VISIBLE
    }
}

/// CPUID.80000001H:EDX's hidden bits: RDTSCP, where the root can't execute it.
pub open spec fn ext1_edx_hidden(c: Config) -> u32 {
    if c.rdtscp {
        0
    } else {
        RDTSCP
    }
}

/// The leaves that the root sees as zeros: the hypervisor range, which hv's discovery leaves
/// answer instead; MONITOR and MWAIT's leaf 05H where they're hidden; leaf 0DH's subleaves for the
/// XSAVE state components that it doesn't see, as the CPU reports a state that neither XCR0 nor
/// IA32_XSS supports; and the leaves of hidden features: DCA's 09H, RDT's 0FH and 10H, SGX's 12H,
/// Processor Trace's 14H, PCONFIG's 1BH, architectural LBRs' 1CH, HRESET's 20H, performance
/// monitoring's 23H, asymmetric RDT's 27H and 28H, SVM's 8000000AH, IBS's 8000001BH, LWP's
/// 8000001CH, memory encryption's 8000001FH, 80000023H, and 80000025H, and QoS's 80000020H.
pub open spec fn zeroed(leaf: u32, subleaf: u32, c: Config) -> bool {
    ||| hypervisor_leaf(leaf)
    ||| leaf == 5 && c.hide_monitor
    ||| leaf == 0xd && subleaf >= 2 && (subleaf >= 32 || visible_states(c) & (1u32 << subleaf) == 0)
    ||| leaf == 9 || leaf == 0xf || leaf == 0x10 || leaf == 0x12 || leaf == 0x14 || leaf == 0x1b
    ||| leaf == 0x1c || leaf == 0x20 || leaf == 0x23 || leaf == 0x27 || leaf == 0x28
    ||| leaf == 0x8000_000a || leaf == 0x8000_001b || leaf == 0x8000_001c || leaf == 0x8000_001f
    ||| leaf == 0x8000_0020 || leaf == 0x8000_0023 || leaf == 0x8000_0025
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

/// Likewise at level type `level_type` of AMD's extended topology leaf 8000_0026H.
pub open spec fn ext_topology_count(c: Config, level_type: u32) -> u16 {
    if 1 <= level_type <= 4 {
        c.ext_topology[level_type - 1]
    } else {
        0
    }
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the root, on a CPU whose own results are
/// `native`, while the root's CR4 is `cr4`. It's the CPU's own results, except:
/// - VMX and SVM belong to hv, and SMX's GETSEC and SVM's SKINIT raise #UD: the root sees none of
///   them, nor SVM's leaf 8000000AH. Nor does it see the hypervisor bit, so that it behaves as on
///   bare metal.
/// - Features that hv can't support: the debug store, whose BTS and PEBS records go to a linear
///   address that stays in effect while hv runs; SGX, since the root has no EPC; Intel
///   Processor Trace, whose output addresses are physical, so EPT wouldn't confine them, with its
///   state in IA32_XSS; PCONFIG, which reprograms memory-encryption keys; FRED, since hv's
///   VMX model assumes FRED transitions are off; AMD's memory encryption (leaves 8000001FH,
///   80000023H, and 80000025H), which v0 doesn't give guests; and CET where the backend doesn't
///   switch its state (`Config`), with its bits in leaf 07H's subleaves 0 and 1 and its IA32_XSS
///   states.
/// - Features whose MSRs the root's MSR policy denies (`msr`), or that would load such MSRs:
///   silicon debug; direct cache access; hardware duty cycling, fast IA32_HWP_REQUEST access, and
///   the hardware feedback interface with Thread Director (leaf 06H's HFI enumeration too); RDT;
///   MPX, whose IA32_BNDCFGS no VM exit switches; bus-lock detection (an IA32_DEBUGCTL bit outside
///   hv's mask); ENQCMD, which needs IA32_PASID; user interrupts; TSX force-abort; architectural
///   LBRs; HRESET; PPIN; Key Locker's IWKey backup; asymmetric RDT, with its leaves 27H and
///   28H; user-mode MSR accesses (USER_MSR); static lockstep (SLSM); IA32_SOC_CAPABILITIES; and
///   the bit that the SDM ties the user interrupts' MSRs to (UINTR_MSRS). The TSC-deadline
///   timer and TSC_ADJUST, where the vendor's MSR table denies IA32_TSC_DEADLINE and
///   IA32_TSC_ADJUST, as AMD's does
///   (`Config`). And AMD's: OSVW, IBS (with its leaf 8000001BH), the watchdog timer, LWP (with
///   its leaf 8000001CH), NodeId, the data-fabric, LLC, and memory controllers' counters (with the
///   controllers' mask in leaf 80000022H), the breakpoint address masks, PerfTsc, hardware
///   asserts, the MCA query MSRs, ProcFeedbackInterface and ProcPowerReporting, IRPERF, QoS's
///   bandwidth enforcement (with QoS's leaf 80000020H), PPIN, SSBD through VIRT_SPEC_CTRL, branch
///   sampling, the prefetch control, CPUID faulting, the FP512 downgrade, and the report of one FP
///   width for every core (HWCR bits), workload classification, the thread's patch level, the SRSO
///   fix (a BP_CFG bit), and the LBR stack with its freeze.
/// - AMD's features that only IA32_EFER bits turn on, where the backend raises #GP for them
///   (hv-svm's `caps::spec::efer_supported`): MCOMMIT, interruptible WBINVD and WBNOINVD, and
///   Upper Address Ignore, in both its versions.
/// - Performance monitoring past what the root's MSR policy serves. Leaf 0AH shows at most version
///   5, 8 general counters, and fixed counters 0 to 3, and a CPU with less keeps its own. The
///   counters that it lists keep their old MSRs on later versions too (SDM, Vol. 3B, 22.2.6.1).
///   Leaf 23H is hidden, with the bit that enumerates it (ARCH_PERFMON_EXT): it lists the counters
///   past those, and tells software that counters also have MSRs from 1900H on, which the policy
///   denies. Some of these turn on architectural PEBS, whose records go to a physical address. On a
///   hybrid processor, leaf 0AH lists only what all the cores have (22.2.9.2), so leaf 23H alone may
///   list a performance core's fourth fixed counter. The policy serves that counter's old MSR, 30CH,
///   so for the root to see it, hv has to filter leaf 23H instead of hiding it. On version 6, the
///   SDM contradicts itself on whether 30CH is there for it (22.2.6.1, and Vol. 4, Table 2-2).
/// - XSAVE state components outside `XCR0_VISIBLE` and `XSS_VISIBLE`, so MPX's, those whose
///   XRSTORS would load denied MSRs, and those whose XSETBV rules hv doesn't model, such as APX's
///   (with its feature bit). The IA32_XSS states go with XSAVES (`Config`). Leaf 0DH's sizes stay the
///   CPU's: EBX counts the states that XCR0 and IA32_XSS enable, which never include hidden ones,
///   and subleaf 0's maximum (ECX) may count hidden states' room, which only enlarges the root's
///   buffers.
/// - Instructions that would raise #UD in the root, because the backend doesn't enable them
///   (`Config`): RDTSCP and RDPID, INVPCID, XSAVES and XRSTORS, and WAITPKG; and total storage
///   encryption's PBNDKB always, whose control no backend enables, and whose MSR the policy denies
///   too. MONITOR and MWAIT, with their leaf 05H, and the bit that shows MWAIT without MONITOR
///   (MWAIT), where their exits are forced. And instructions whose MSR exits hv doesn't model:
///   RDMSRLIST and WRMSRLIST (MSRLIST), and the immediate forms of RDMSR and WRMSRNS (MSR_IMM). On
///   AMD, instructions that no control block of hv's lets a guest run: MONITORX and MWAITX, INVLPGB
///   and TLBSYNC, and RDPRU.
/// - RDSEED, where on some CPU it may report success for a number that isn't random (`Config`).
///   The root's Linux knows those CPUs too, but hides RDSEED from its user space through an MSR that
///   the root's MSR policy denies.
/// - Physical-address bits that the root's identity tables don't map, where `Config` says so
///   (`address_sizes`).
/// - IA32_ARCH_CAPABILITIES is always enumerated: hv emulates its reads, to report the x2APIC as
///   locked.
/// - OSXSAVE and OSPKE mirror the root's CR4, since `native` reflects hv's.
/// - Leaves 0BH and 1FH count the root's logical processors (`Config::topology`), and keep the
///   CPU's x2APIC ID, levels, and APIC-ID shifts. AMD's extended topology leaf 8000_0026H does too,
///   by its own level types (`Config::ext_topology`), and keeps its other fields as well.
/// - The `zeroed` leaves, the hypervisor range among them, are zeros.
/// - AMD's bits and leaves are hidden whatever the vendor: Intel's processors leave those bits
///   clear and don't have those leaves, so the view needs no vendor. These of Intel's don't need one
///   either: performance monitoring, PBNDKB, asymmetric RDT, SOC_CAPABILITIES, UINTR_MSRS,
///   USER_MSR, and SLSM. AMD reserves leaf 0AH and their bits of leaf 07H's subleaf 1, and its
///   processors have no leaf 23H, 27H, or 28H.
/// - Two of AMD's features stay though hv denies the root their controls: Core Performance Boost,
///   whose HWCR bit only turns it off, and data-segment limits in 64-bit mode (EFER.LMSLE), since a
///   CPU without them says so with a set bit (80000008H:EBX[20]), and the view sets no feature's bit
///   but IA32_ARCH_CAPABILITIES, OSXSAVE, and OSPKE.
pub open spec fn view(leaf: u32, subleaf: u32, native: Regs, cr4: u64, c: Config) -> Regs {
    if zeroed(leaf, subleaf, c) {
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
            edx: (native.edx & !leaf7_edx_hidden(c)) | ARCH_CAPABILITIES,
            ..native
        }
    } else if leaf == 7 && subleaf == 1 {
        Regs {
            eax: native.eax & !LEAF7_1_EAX_HIDDEN,
            ebx: native.ebx & !LEAF7_1_EBX_HIDDEN,
            ecx: native.ecx & !LEAF7_1_ECX_HIDDEN,
            edx: native.edx & !leaf7_1_edx_hidden(c),
        }
    } else if leaf == 0xa {
        Regs {
            eax: (native.eax & 0xffff_0000) | (at_most((native.eax >> 8) & 0xff, PMU_GENERAL) << 8)
                | at_most(native.eax & 0xff, PMU_VERSION),
            ecx: native.ecx & PMU_FIXED_MASK,
            edx: (native.edx & !0x1f) | at_most(native.edx & 0x1f, PMU_FIXED),
            ..native
        }
    } else if leaf == 0xd && subleaf == 0 {
        Regs { eax: native.eax & XCR0_VISIBLE, edx: 0, ..native }
    } else if leaf == 0xd && subleaf == 1 {
        if c.xsaves {
            Regs { ecx: native.ecx & xss_visible(c), edx: 0, ..native }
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
    } else if leaf == 0x8000_0026 && ext_topology_count(c, (native.ecx >> 8) & 0xff) != 0 {
        let count = ext_topology_count(c, (native.ecx >> 8) & 0xff);
        Regs { ebx: (native.ebx & 0xffff_0000) | count as u32, ..native }
    } else if leaf == 0x8000_0001 {
        Regs { ecx: native.ecx & !EXT1_ECX_HIDDEN, edx: native.edx & !ext1_edx_hidden(c), ..native }
    } else if leaf == 0x8000_0007 {
        Regs { ebx: native.ebx & !EXT7_EBX_HIDDEN, edx: native.edx & !EXT7_EDX_HIDDEN, ..native }
    } else if leaf == 0x8000_0008 {
        Regs { eax: address_sizes(native.eax, c), ebx: native.ebx & !EXT8_EBX_HIDDEN, ..native }
    } else if leaf == 0x8000_0021 {
        Regs { eax: native.eax & !EXT21_EAX_HIDDEN, ecx: native.ecx & !EXT21_ECX_HIDDEN, ..native }
    } else if leaf == 0x8000_0022 {
        Regs {
            eax: native.eax & !EXT22_EAX_HIDDEN,
            ebx: native.ebx & EXT22_EBX_VISIBLE,
            ecx: 0,
            ..native
        }
    } else {
        native
    }
}

} // verus!
