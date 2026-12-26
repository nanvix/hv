// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's MSR policy guarantees.

use vstd::prelude::*;

use super::spec::{amd_table, avoids, decides, kind, lookup, sorted, table};
use super::*;

verus! {

/// The MSRs that hv hides never reach the hardware from the root, so the root can't point the
/// hardware at memory that EPT doesn't confine or reconfigure what hv relies on: the VMX
/// capabilities, SMM's monitor control, SGX's launch-enclave hashes, Remote Action Requests (EDH to
/// F0H), the debug store and PEBS, Processor Trace, FRED, the SMRRs and PRMRRs, and hardware
/// feedback raise #GP.
pub proof fn lemma_hidden(msr: u32, write: bool)
    requires
        0x480 <= msr <= 0x493 || msr == 0x9b || 0x8c <= msr <= 0x8f || 0xed <= msr <= 0xf0 || msr
            == 0x600 || 0x3f1 <= msr <= 0x3f7 || 0x560 <= msr <= 0x58f || 0x1cc <= msr <= 0x1d4
            || 0x1f2 <= msr <= 0x1f5 || 0x17d0 <= msr <= 0x17d2,
    ensures
        table(msr, write) == Gp,
{
    assert(avoids(TABLE@, 0x480, 0x493) && avoids(TABLE@, 0x9b, 0x9b)) by (compute);
    assert(avoids(TABLE@, 0x8c, 0x8f) && avoids(TABLE@, 0x600, 0x600)) by (compute);
    assert(avoids(TABLE@, 0x3f1, 0x3f7) && avoids(TABLE@, 0x560, 0x58f)) by (compute);
    assert(avoids(TABLE@, 0x1cc, 0x1d4) && avoids(TABLE@, 0x1f2, 0x1f5)) by (compute);
    assert(avoids(TABLE@, 0x17d0, 0x17d2) && avoids(TABLE@, 0xed, 0xf0)) by (compute);
    if 0x480 <= msr <= 0x493 {
        lemma_gap(TABLE@, 0x480, 0x493, msr, write);
    } else if msr == 0x9b {
        lemma_gap(TABLE@, 0x9b, 0x9b, msr, write);
    } else if 0x8c <= msr <= 0x8f {
        lemma_gap(TABLE@, 0x8c, 0x8f, msr, write);
    } else if 0xed <= msr <= 0xf0 {
        lemma_gap(TABLE@, 0xed, 0xf0, msr, write);
    } else if msr == 0x600 {
        lemma_gap(TABLE@, 0x600, 0x600, msr, write);
    } else if 0x3f1 <= msr <= 0x3f7 {
        lemma_gap(TABLE@, 0x3f1, 0x3f7, msr, write);
    } else if 0x560 <= msr <= 0x58f {
        lemma_gap(TABLE@, 0x560, 0x58f, msr, write);
    } else if 0x1cc <= msr <= 0x1d4 {
        lemma_gap(TABLE@, 0x1cc, 0x1d4, msr, write);
    } else if 0x1f2 <= msr <= 0x1f5 {
        lemma_gap(TABLE@, 0x1f2, 0x1f5, msr, write);
    } else {
        lemma_gap(TABLE@, 0x17d0, 0x17d2, msr, write);
    }
}

/// AMD's MSRs never reach the hardware from the root: the table lists neither TSC_RATIO
/// (C000_0104H) nor any of AMD's system MSRs (C001_0000H to C001_1FFFH), so they raise #GP. They
/// include every AMD MSR that hv-spec seals or whose bits it pins (`intercepts::sealed`,
/// `intercepts::pinned`).
pub proof fn lemma_amd(msr: u32, write: bool)
    requires
        msr == 0xc000_0104 || 0xc001_0000 <= msr <= 0xc001_1fff,
    ensures
        table(msr, write) == Gp,
{
    assert(avoids(TABLE@, 0xc000_0104, 0xc000_0104)) by (compute);
    assert(avoids(TABLE@, 0xc001_0000, 0xc001_1fff)) by (compute);
    if msr == 0xc000_0104 {
        lemma_gap(TABLE@, 0xc000_0104, 0xc000_0104, msr, write);
    } else {
        lemma_gap(TABLE@, 0xc001_0000, 0xc001_1fff, msr, write);
    }
}

/// The MSRs that hv virtualizes reach their handlers, and writes to their read-only ones raise
/// #GP. So do writes to TME's, which the root reads natively.
pub proof fn lemma_virtualized(msr: u32, write: bool)
    ensures
        table(0x3a, false) == FeatureControl && table(0x3a, true) == Gp,
        table(0x10a, false) == ArchCapabilities && table(0x10a, true) == Gp,
        table(0xcf, false) == CoreCapabilities && table(0xcf, true) == Gp,
        table(0xbd, false) == XapicDisableStatus && table(0xbd, true) == Gp,
        table(0x1b, true) == ApicBase && table(0x79, true) == MicrocodeUpdate,
        table(0x1d9, true) == DebugCtl && table(0xda0, true) == Xss && table(0x830, true) == Icr,
        table(0x1a0, true) == MiscEnable,
        table(0xfe, false) == Mtrr && table(0xfe, true) == Gp,
        0x981 <= msr <= 0x984 ==> table(msr, write) == if write {
            Gp
        } else {
            Native
        },
        0x200 <= msr <= 0x21f || msr == 0x250 || msr == 0x258 || msr == 0x259 || 0x268 <= msr
            <= 0x26f || msr == 0x2ff ==> table(msr, write) == Mtrr,
{
    assert(table(0x3a, false) == FeatureControl && table(0x3a, true) == Gp) by (compute);
    assert(table(0x10a, false) == ArchCapabilities && table(0x10a, true) == Gp) by (compute);
    assert(table(0xcf, false) == CoreCapabilities && table(0xcf, true) == Gp) by (compute);
    assert(table(0x1a0, true) == MiscEnable) by (compute);
    assert(table(0xbd, false) == XapicDisableStatus && table(0xbd, true) == Gp) by (compute);
    assert(table(0x1b, true) == ApicBase && table(0x79, true) == MicrocodeUpdate) by (compute);
    assert(table(0x1d9, true) == DebugCtl && table(0xda0, true) == Xss) by (compute);
    assert(table(0x830, true) == Icr && decides(TABLE@, 0x981, 0x984, Native, Gp)) by (compute);
    assert(table(0xfe, false) == Mtrr && table(0xfe, true) == Gp) by (compute);
    assert(decides(TABLE@, 0x200, 0x21f, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x250, 0x250, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x258, 0x259, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x268, 0x26f, Mtrr, Mtrr)) by (compute);
    assert(decides(TABLE@, 0x2ff, 0x2ff, Mtrr, Mtrr)) by (compute);
    if 0x200 <= msr <= 0x21f {
        lemma_decides(TABLE@, 0x200, 0x21f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x250 {
        lemma_decides(TABLE@, 0x250, 0x250, Mtrr, Mtrr, msr, write);
    } else if msr == 0x258 || msr == 0x259 {
        lemma_decides(TABLE@, 0x258, 0x259, Mtrr, Mtrr, msr, write);
    } else if 0x268 <= msr <= 0x26f {
        lemma_decides(TABLE@, 0x268, 0x26f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x2ff {
        lemma_decides(TABLE@, 0x2ff, 0x2ff, Mtrr, Mtrr, msr, write);
    } else if 0x981 <= msr <= 0x984 {
        lemma_decides(TABLE@, 0x981, 0x984, Native, Gp, msr, write);
    }
}

/// The table is sorted.
pub(super) proof fn lemma_table_sorted()
    ensures
        sorted(TABLE@),
{
    assert(sorted(TABLE@)) by (compute);
}

/// AMD's table is sorted.
pub(super) proof fn lemma_amd_sorted()
    ensures
        sorted(AMD@),
{
    assert(sorted(AMD@)) by (compute);
}

/// On AMD, no write of the root's reaches an MSR that hv owns: SYSCFG, HWCR, the IORRs, TOP_MEM,
/// TOP_MEM2, NB_CFG, and the microcode loader (C001_0010H, and C001_0015H to C001_0020H); SVM's
/// and SMM's (C001_0111H to C001_011BH); and hv's configuration MSRs (LS_CFG, FP_CFG, DE_CFG,
/// BP_CFG, and DE_CFG2). Such writes are dropped, or raise #GP.
pub proof fn lemma_amd_owned(msr: u32)
    requires
        msr == 0xc001_0010 || 0xc001_0015 <= msr <= 0xc001_0020 || 0xc001_0111 <= msr <= 0xc001_011b
            || msr == 0xc001_1020 || 0xc001_1028 <= msr <= 0xc001_1029 || msr == 0xc001_102e || msr
            == 0xc001_10e3,
    ensures
        amd_table(msr, true) == Gp || amd_table(msr, true) == Dropped,
{
    assert(decides(AMD@, 0xc001_0010, 0xc001_0010, Forward, Dropped)) by (compute);
    assert(decides(AMD@, 0xc001_0015, 0xc001_0015, Forward, Dropped)) by (compute);
    assert(avoids(AMD@, 0xc001_0016, 0xc001_0019)) by (compute);
    assert(decides(AMD@, 0xc001_001a, 0xc001_001a, Forward, Gp)) by (compute);
    assert(avoids(AMD@, 0xc001_001b, 0xc001_001c)) by (compute);
    assert(decides(AMD@, 0xc001_001d, 0xc001_001d, Forward, Gp)) by (compute);
    assert(avoids(AMD@, 0xc001_001e, 0xc001_001e)) by (compute);
    assert(decides(AMD@, 0xc001_001f, 0xc001_001f, Forward, Dropped)) by (compute);
    assert(decides(AMD@, 0xc001_0020, 0xc001_0020, Gp, Dropped)) by (compute);
    assert(avoids(AMD@, 0xc001_0111, 0xc001_011b) && avoids(AMD@, 0xc001_1020, 0xc001_1020))
        by (compute);
    assert(avoids(AMD@, 0xc001_1028, 0xc001_1029) && avoids(AMD@, 0xc001_102e, 0xc001_102e))
        by (compute);
    assert(avoids(AMD@, 0xc001_10e3, 0xc001_10e3)) by (compute);
    if msr == 0xc001_0010 {
        lemma_decides(AMD@, 0xc001_0010, 0xc001_0010, Forward, Dropped, msr, true);
    } else if msr == 0xc001_0015 {
        lemma_decides(AMD@, 0xc001_0015, 0xc001_0015, Forward, Dropped, msr, true);
    } else if msr <= 0xc001_0019 {
        lemma_gap(AMD@, 0xc001_0016, 0xc001_0019, msr, true);
    } else if msr == 0xc001_001a {
        lemma_decides(AMD@, 0xc001_001a, 0xc001_001a, Forward, Gp, msr, true);
    } else if msr <= 0xc001_001c {
        lemma_gap(AMD@, 0xc001_001b, 0xc001_001c, msr, true);
    } else if msr == 0xc001_001d {
        lemma_decides(AMD@, 0xc001_001d, 0xc001_001d, Forward, Gp, msr, true);
    } else if msr == 0xc001_001e {
        lemma_gap(AMD@, 0xc001_001e, 0xc001_001e, msr, true);
    } else if msr == 0xc001_001f {
        lemma_decides(AMD@, 0xc001_001f, 0xc001_001f, Forward, Dropped, msr, true);
    } else if msr == 0xc001_0020 {
        lemma_decides(AMD@, 0xc001_0020, 0xc001_0020, Gp, Dropped, msr, true);
    } else if msr <= 0xc001_011b {
        lemma_gap(AMD@, 0xc001_0111, 0xc001_011b, msr, true);
    } else if msr == 0xc001_1020 {
        lemma_gap(AMD@, 0xc001_1020, 0xc001_1020, msr, true);
    } else if msr <= 0xc001_1029 {
        lemma_gap(AMD@, 0xc001_1028, 0xc001_1029, msr, true);
    } else if msr == 0xc001_102e {
        lemma_gap(AMD@, 0xc001_102e, 0xc001_102e, msr, true);
    } else {
        lemma_gap(AMD@, 0xc001_10e3, 0xc001_10e3, msr, true);
    }
}

/// On AMD, the root's accesses to the MSRs that hv-spec seals, other than IA32_APIC_BASE and the
/// MSRs that hv owns in C001_0010H to C001_0020H (`lemma_amd_owned`), and to IA32_MISC_ENABLE,
/// whose bits hv-spec pins, never reach the processor: AMD's table lists none of them, so they
/// raise #GP. They are Intel's (the feature control, the microcode trigger, SMM's monitor control,
/// Remote Action Requests, IA32_MISC_ENABLE, the SMRRs and PRMRRs, PEBS, Processor Trace, the debug
/// store, TME's, and hardware feedback), TSC_RATIO, the SMI trap and trigger registers and
/// MMIO_CFG_BASE_ADDR (C001_0050H to C001_0058H), SMM's and SVM's (C001_0111H to C001_011BH, which
/// hv owns too), VMPAGE_FLUSH (C001_011EH), SEV's and SNP's (C001_0130H to C001_013AH), and the
/// CPUID overrides.
pub proof fn lemma_amd_hidden(msr: u32, write: bool)
    requires
        msr == 0x3a || msr == 0x79 || msr == 0x9b || 0xed <= msr <= 0xf0 || msr == 0x1a0 || 0x1f2
            <= msr <= 0x1f5 || 0x3f1 <= msr <= 0x3f7 || 0x560 <= msr <= 0x58f || msr == 0x600
            || 0x982 <= msr <= 0x984 || 0x17d0 <= msr <= 0x17d2 || msr == 0xc000_0104 || 0xc001_0050
            <= msr <= 0xc001_0058 || 0xc001_0111 <= msr <= 0xc001_013a || 0xc001_1002 <= msr
            <= 0xc001_1005,
    ensures
        amd_table(msr, write) == Gp,
{
    assert(avoids(AMD@, 0x1c, 0x47) && avoids(AMD@, 0x4a, 0x8a)) by (compute);
    assert(avoids(AMD@, 0x8c, 0xbc) && avoids(AMD@, 0xed, 0xf0)) by (compute);
    assert(avoids(AMD@, 0x17c, 0x1d8) && avoids(AMD@, 0x1da, 0x1ff)) by (compute);
    assert(avoids(AMD@, 0x300, 0x3ff) && avoids(AMD@, 0x480, 0x7ff)) by (compute);
    assert(avoids(AMD@, 0x900, 0xd9f) && avoids(AMD@, 0xda1, 0xc000_007f)) by (compute);
    assert(avoids(AMD@, 0xc000_0104, 0xc000_02ff)) by (compute);
    assert(avoids(AMD@, 0xc001_0021, 0xc001_0060) && avoids(AMD@, 0xc001_006c, 0xc001_01ff))
        by (compute);
    assert(avoids(AMD@, 0xc001_02b6, 0xffff_ffff)) by (compute);
    if msr <= 0x47 {
        lemma_gap(AMD@, 0x1c, 0x47, msr, write);
    } else if msr <= 0x8a {
        lemma_gap(AMD@, 0x4a, 0x8a, msr, write);
    } else if msr <= 0xbc {
        lemma_gap(AMD@, 0x8c, 0xbc, msr, write);
    } else if msr <= 0xf0 {
        lemma_gap(AMD@, 0xed, 0xf0, msr, write);
    } else if msr <= 0x1d8 {
        lemma_gap(AMD@, 0x17c, 0x1d8, msr, write);
    } else if msr <= 0x1ff {
        lemma_gap(AMD@, 0x1da, 0x1ff, msr, write);
    } else if msr <= 0x3ff {
        lemma_gap(AMD@, 0x300, 0x3ff, msr, write);
    } else if msr <= 0x7ff {
        lemma_gap(AMD@, 0x480, 0x7ff, msr, write);
    } else if msr <= 0xd9f {
        lemma_gap(AMD@, 0x900, 0xd9f, msr, write);
    } else if msr <= 0xc000_007f {
        lemma_gap(AMD@, 0xda1, 0xc000_007f, msr, write);
    } else if msr <= 0xc000_02ff {
        lemma_gap(AMD@, 0xc000_0104, 0xc000_02ff, msr, write);
    } else if msr <= 0xc001_0060 {
        lemma_gap(AMD@, 0xc001_0021, 0xc001_0060, msr, write);
    } else if msr <= 0xc001_01ff {
        lemma_gap(AMD@, 0xc001_006c, 0xc001_01ff, msr, write);
    } else {
        lemma_gap(AMD@, 0xc001_02b6, 0xffff_ffff, msr, write);
    }
}

/// On AMD, IA32_TSC_ADJUST and IA32_TSC_DEADLINE raise #GP, as `cpuid::Config::hide_tsc_msrs`,
/// which hides their CPUID bits from the root, has it.
pub proof fn lemma_amd_tsc(msr: u32, write: bool)
    requires
        msr == 0x3b || msr == 0x6e0,
    ensures
        amd_table(msr, write) == Gp,
{
    assert(avoids(AMD@, 0x1c, 0x47) && avoids(AMD@, 0x480, 0x7ff)) by (compute);
    if msr == 0x3b {
        lemma_gap(AMD@, 0x1c, 0x47, msr, write);
    } else {
        lemma_gap(AMD@, 0x480, 0x7ff, msr, write);
    }
}

/// On AMD, the MSRs that hv virtualizes reach their handlers: IA32_APIC_BASE's writes, the ICR's,
/// IA32_DEBUGCTL's, whose branch trace hv checks, IA32_XSS's, and the MTRRs.
pub proof fn lemma_amd_virtualized(msr: u32, write: bool)
    ensures
        amd_table(0x1b, true) == ApicBase && amd_table(0x830, true) == Icr,
        amd_table(0x1d9, true) == DebugCtlBtf && amd_table(0xda0, true) == Xss,
        0x200 <= msr <= 0x21f || msr == 0x250 || msr == 0x258 || msr == 0x259 || 0x268 <= msr
            <= 0x26f || msr == 0x2ff ==> amd_table(msr, write) == Mtrr,
{
    assert(amd_table(0x1b, true) == ApicBase && amd_table(0x830, true) == Icr) by (compute);
    assert(amd_table(0x1d9, true) == DebugCtlBtf && amd_table(0xda0, true) == Xss) by (compute);
    assert(decides(AMD@, 0x200, 0x21f, Mtrr, Mtrr)) by (compute);
    assert(decides(AMD@, 0x250, 0x250, Mtrr, Mtrr)) by (compute);
    assert(decides(AMD@, 0x258, 0x259, Mtrr, Mtrr)) by (compute);
    assert(decides(AMD@, 0x268, 0x26f, Mtrr, Mtrr)) by (compute);
    assert(decides(AMD@, 0x2ff, 0x2ff, Mtrr, Mtrr)) by (compute);
    if 0x200 <= msr <= 0x21f {
        lemma_decides(AMD@, 0x200, 0x21f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x250 {
        lemma_decides(AMD@, 0x250, 0x250, Mtrr, Mtrr, msr, write);
    } else if msr == 0x258 || msr == 0x259 {
        lemma_decides(AMD@, 0x258, 0x259, Mtrr, Mtrr, msr, write);
    } else if 0x268 <= msr <= 0x26f {
        lemma_decides(AMD@, 0x268, 0x26f, Mtrr, Mtrr, msr, write);
    } else if msr == 0x2ff {
        lemma_decides(AMD@, 0x2ff, 0x2ff, Mtrr, Mtrr, msr, write);
    }
}

/// The root reaches its x2APIC's registers (800H to 8FFH) natively, but for the writes that hv
/// makes for it: the ICR's, which hv emulates, and, on AMD's processors where `config.forward_tpr`
/// says so, the TPR's (808H), which hv makes on the same CPU, since another hypervisor's nested SVM
/// may not complete the root's own. So, within the x2APIC's range, `forward_tpr` changes what hv
/// does with the TPR's writes alone, and only on AMD's processors.
pub proof fn lemma_x2apic(msr: u32, write: bool, config: Config)
    requires
        0x800 <= msr <= 0x8ff,
    ensures
        kind(msr, write, config) == if write && msr == 0x830 {
            Icr
        } else if write && msr == 0x808 && config.forward_tpr && config.vendor == Vendor::Amd {
            Forward
        } else {
            Native
        },
{
    assert(decides(TABLE@, 0x800, 0x82f, Native, Native)) by (compute);
    assert(decides(TABLE@, 0x830, 0x830, Native, Icr)) by (compute);
    assert(decides(TABLE@, 0x831, 0x8ff, Native, Native)) by (compute);
    assert(decides(AMD@, 0x800, 0x807, Native, Native)) by (compute);
    assert(decides(AMD@, 0x808, 0x808, Native, Tpr)) by (compute);
    assert(decides(AMD@, 0x809, 0x82f, Native, Native)) by (compute);
    assert(decides(AMD@, 0x830, 0x830, Native, Icr)) by (compute);
    assert(decides(AMD@, 0x831, 0x8ff, Native, Native)) by (compute);
    match config.vendor {
        Vendor::Intel => {
            if msr <= 0x82f {
                lemma_decides(TABLE@, 0x800, 0x82f, Native, Native, msr, write);
            } else if msr == 0x830 {
                lemma_decides(TABLE@, 0x830, 0x830, Native, Icr, msr, write);
            } else {
                lemma_decides(TABLE@, 0x831, 0x8ff, Native, Native, msr, write);
            }
        },
        Vendor::Amd => {
            if msr <= 0x807 {
                lemma_decides(AMD@, 0x800, 0x807, Native, Native, msr, write);
            } else if msr == 0x808 {
                lemma_decides(AMD@, 0x808, 0x808, Native, Tpr, msr, write);
            } else if msr <= 0x82f {
                lemma_decides(AMD@, 0x809, 0x82f, Native, Native, msr, write);
            } else if msr == 0x830 {
                lemma_decides(AMD@, 0x830, 0x830, Native, Icr, msr, write);
            } else {
                lemma_decides(AMD@, 0x831, 0x8ff, Native, Native, msr, write);
            }
        },
    }
}

/// In a sorted table, an MSR below the first range is in none.
pub(super) proof fn lemma_below(t: Seq<(u32, u32, Kind, Kind)>, msr: u32, write: bool)
    requires
        sorted(t),
        t.len() > 0,
        msr < t[0].0,
    ensures
        lookup(t, msr, write) == Gp,
    decreases t.len(),
{
    if t.len() > 1 {
        assert(t.drop_first()[0] == t[1]);
        lemma_below(t.drop_first(), msr, write);
    } else {
        assert(lookup(t.drop_first(), msr, write) == Gp);
    }
}

/// An MSR in a gap of the table is denied.
proof fn lemma_gap(t: Seq<(u32, u32, Kind, Kind)>, lo: u32, hi: u32, msr: u32, write: bool)
    requires
        avoids(t, lo, hi),
        lo <= msr <= hi,
    ensures
        lookup(t, msr, write) == Gp,
    decreases t.len(),
{
    if t.len() > 0 {
        // `avoids` puts the first range outside `lo..=hi`, which holds `msr`, so `lookup` goes on.
        assert(t[0].1 < msr || msr < t[0].0);
        assert(lookup(t, msr, write) == lookup(t.drop_first(), msr, write));
        lemma_gap(t.drop_first(), lo, hi, msr, write);
    }
}

/// An MSR in a range that decides it gets that range's kinds.
proof fn lemma_decides(
    t: Seq<(u32, u32, Kind, Kind)>,
    lo: u32,
    hi: u32,
    read: Kind,
    written: Kind,
    msr: u32,
    write: bool,
)
    requires
        decides(t, lo, hi, read, written),
        lo <= msr <= hi,
    ensures
        lookup(t, msr, write) == if write {
            written
        } else {
            read
        },
    decreases t.len(),
{
    if t[0].1 < lo || hi < t[0].0 {
        lemma_decides(t.drop_first(), lo, hi, read, written, msr, write);
    }
}

} // verus!
