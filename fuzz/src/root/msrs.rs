// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's MSRs: the MSR policy (`hv_partition::root::msr`), and the shadow MTRRs that it hands
//! the MTRRs to (`hv_partition::root::mtrr`). A run checks what root-partition.md says of them:
//! - default-deny: an MSR outside the policy's table raises #GP, and so do the VMX capability
//!   MSRs; the MSR filter makes the accesses that hv handles exit, and only those; and the MSRs
//!   that the document doesn't name are the root's own or denied, exactly as the table's row for
//!   the access's direction says, which the target finds with a scan of its own;
//! - IA32_FEATURE_CONTROL reads as locked, without its VMX, SENTER, and SGX enables;
//!   IA32_ARCH_CAPABILITIES and IA32_CORE_CAPABILITIES read as the CPU's, without the MSRs that the
//!   root can't use, and the former enumerates IA32_XAPIC_DISABLE_STATUS, which reports the x2APIC
//!   as locked; writes to them raise #GP;
//! - an IA32_APIC_BASE write that leaves x2APIC mode or moves the APIC raises #GP, and the others
//!   change nothing; microcode loads are dropped; IA32_DEBUGCTL takes LBR, BTF, and the freezes of
//!   the LBRs on a PMI and of the counters in SMM only, and of those only what the CPUs take; an
//!   IA32_MISC_ENABLE write that changes a bit that hv depends on raises #GP; IA32_XSS takes only
//!   the states that the root's CPUID reports, and none without XSAVES; x2APIC ICR writes go to
//!   hv's INIT and SIPI emulation; every other access that exits raises #GP;
//! - the MTRRs: the root reads the CPU's MTRRs from boot, with at most 16 variable ranges; a write
//!   that the SDM allows, given the root's IA32_MTRRCAP and the CPU's MAXPHYADDR, changes the MTRR
//!   that it names and no other, and any other write raises #GP and changes nothing;
//! - on AMD's processors, the table is AMD's, and Intel's MSRs are denied, as AMD's are on Intel's:
//!   hv reads and writes for the root the SMCA banks, the event selects and counters, the P-states,
//!   CPPC, and RAPL's energy, and reads SYSCFG, HWCR, TOP_MEM, TOP_MEM2, and NB_CFG; it drops the
//!   writes to SYSCFG, HWCR, NB_CFG, and the microcode loader; IA32_DEBUGCTL takes BTF only; and an
//!   event-select write that sets HostOnly raises #GP.

use arbitrary::Arbitrary;
use hv_partition::root::msr::{self, AMD, Kind, Outcome, TABLE};
use hv_partition::root::mtrr::{Mtrrs, Write};

// The MSR bits that the model checks, as the SDM numbers them (Vol. 4), rather than the policy's
// constants, so that a policy that drifts from root-partition.md fails here.
/// IA32_FEATURE_CONTROL: the lock; and the bits that the root never sees set: VMX inside and
/// outside SMX (1 and 2), the SENTER enables (8 to 15), and SGX's launch control and global enable
/// (17 and 18).
const FEATURE_CONTROL_LOCK: u64 = 1;
const FEATURE_CONTROL_HIDDEN: u64 = (0b11 << 1) | (0xff << 8) | (0b11 << 17);
/// IA32_ARCH_CAPABILITIES: XAPIC_DISABLE, which enumerates IA32_XAPIC_DISABLE_STATUS; and the bits
/// that enumerate MSRs that the root can't use: MCU_CONTROL (9), MISC_PACKAGE_CTLS (10),
/// ENERGY_FILTERING_CTL (11), MCU_ENUMERATION (16), MCU_EXTENDED_SERVICE (22),
/// OVERCLOCKING_STATUS (23), PBOPT_SUPPORT (32), and a hypervisor's virtual MSRs (63).
const XAPIC_DISABLE: u64 = 1 << 21;
const ARCH_CAPABILITIES_HIDDEN: u64 =
    (0b111 << 9) | (1 << 16) | (1 << 22) | (1 << 23) | (1 << 32) | (1 << 63);
/// IA32_CORE_CAPABILITIES' bits that enumerate MSRs that the root can't use: STLB_QOS (0), Remote
/// Action Requests (1), INTEGRITY_CAPABILITIES (2), which enumerates the in-field scan MSRs, and
/// SNOOP_FILTER_QOS (6).
const CORE_CAPABILITIES_HIDDEN: u64 = 0b111 | (1 << 6);
/// IA32_XAPIC_DISABLE_STATUS' LEGACY_XAPIC_DISABLED: the x2APIC is locked.
const LEGACY_XAPIC_DISABLED: u64 = 1;
/// IA32_APIC_BASE's BSP flag, which a write may change: the processor ignores it.
const APIC_BASE_BSP: u64 = 1 << 8;
/// IA32_DEBUGCTL's LBR, BTF, FREEZE_LBRS_ON_PMI, and FREEZE_WHILE_SMM, which the root may set where
/// the CPUs take them.
const DEBUGCTL_ALLOWED: u64 = 0b11 | (1 << 11) | (1 << 14);
/// IA32_DEBUGCTL's BTF, the only bit that the root may set on AMD.
const DEBUGCTL_BTF: u64 = 0b10;
/// An AMD event select's HostOnly, as the APM numbers it (Vol. 2).
const HOST_ONLY: u64 = 1 << 41;
/// IA32_MISC_ENABLE's ENABLE MONITOR FSM, Limit CPUID Maxval, and XD Bit Disable.
const MISC_ENABLE_FIXED: u64 = (1 << 18) | (1 << 22) | (1 << 34);
/// IA32_MTRRCAP's VCNT, FIX, and WC.
const CAP_VCNT: u64 = 0xff;
const CAP_FIX: u64 = 1 << 8;
const CAP_WC: u64 = 1 << 10;

/// IA32_MTRRCAP and IA32_MTRR_DEF_TYPE.
const MTRRCAP: u32 = 0xfe;
const DEF_TYPE: u32 = 0x2ff;

/// The fixed-range MTRRs, in address order: IA32_MTRR_FIX64K_00000, IA32_MTRR_FIX16K_80000 and
/// _A0000, and IA32_MTRR_FIX4K_C0000 to _F8000.
const FIXED: [u32; 11] = [
    0x250, 0x258, 0x259, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f,
];

/// The 16 variable ranges that the root can have: IA32_MTRR_PHYSBASEn at 200H + 2n and
/// IA32_MTRR_PHYSMASKn at 201H + 2n.
const VARIABLE: [u32; 32] = {
    let mut msrs = [0; 32];
    let mut i = 0;
    while i < 32 {
        msrs[i] = 0x200 + i as u32;
        i += 1;
    }
    msrs
};

/// Every MTRR that the root can have: IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, the fixed-range MTRRs, and
/// the variable ranges'.
const MTRRS: [u32; 45] = {
    let mut all = [MTRRCAP; 45];
    all[1] = DEF_TYPE;
    let mut i = 0;
    while i < FIXED.len() {
        all[2 + i] = FIXED[i];
        i += 1;
    }
    let mut i = 0;
    while i < VARIABLE.len() {
        all[2 + FIXED.len() + i] = VARIABLE[i];
        i += 1;
    }
    all
};

/// An MSR.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Msr {
    /// One of the MSRs of the policy's tables, Intel's and then AMD's: range `range`, mod their
    /// number, from its first MSR plus `offset`, mod the range's length.
    Listed {
        range: u8,
        offset: u32,
    },
    /// One of the MTRRs (`MTRRS`), mod their number.
    Mtrr(u8),
    Any(u32),
}

impl Msr {
    pub(crate) fn value(self) -> u32 {
        match self {
            Msr::Listed { range, offset } => {
                let n = usize::from(range) % (TABLE.len() + AMD.len());
                let (first, last, ..) = if n < TABLE.len() {
                    TABLE[n]
                } else {
                    AMD[n - TABLE.len()]
                };
                first + offset % (last - first + 1)
            }
            Msr::Mtrr(n) => MTRRS[usize::from(n) % MTRRS.len()],
            Msr::Any(msr) => msr,
        }
    }
}

/// The CPU's MSRs that the policy reports or checks (`msr::Env`), whether hv switches
/// IA32_SPEC_CTRL, whether it makes the root's x2APIC TPR writes, whether the CPU is AMD's rather
/// than Intel's, and the IA32_DEBUGCTL bits that every CPU takes (`msr::Config`).
#[derive(Arbitrary, Debug, Clone, Copy, Default, PartialEq)]
pub(crate) struct Env {
    pub(crate) feature_control: u64,
    pub(crate) arch_capabilities: u64,
    pub(crate) core_capabilities: Option<u64>,
    pub(crate) misc_enable: u64,
    pub(crate) apic_base: u64,
    pub(crate) xss: Option<u64>,
    pub(crate) spec_ctrl: bool,
    pub(crate) forward_tpr: bool,
    pub(crate) amd: bool,
    pub(crate) debugctl: u64,
}

impl Env {
    pub(crate) fn env(self) -> msr::Env {
        msr::Env {
            feature_control: self.feature_control,
            arch_capabilities: self.arch_capabilities,
            core_capabilities: self.core_capabilities,
            misc_enable: self.misc_enable,
            apic_base: self.apic_base,
            xss: self.xss,
        }
    }

    pub(crate) fn config(self) -> msr::Config {
        msr::Config {
            spec_ctrl: self.spec_ctrl,
            forward_tpr: self.forward_tpr,
            vendor: if self.amd {
                msr::Vendor::Amd
            } else {
                msr::Vendor::Intel
            },
            debugctl: self.debugctl,
        }
    }
}

/// The CPU's MTRRs at boot (`Mtrrs::new`), and its MAXPHYADDR.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub(super) struct Boot {
    pub(super) cap: u64,
    pub(super) def_type: u64,
    pub(super) fixed: [u64; 11],
    pub(super) variable: [u64; 32],
    pub(super) maxphyaddr: u8,
}

/// The root's shadow MTRRs, and the MAXPHYADDR of the CPU that they come from.
pub(super) struct Shadow {
    mtrrs: Mtrrs,
    maxphyaddr: u8,
}

impl Boot {
    /// The root's shadow MTRRs at boot, unless hv can't make one for this MAXPHYADDR. Checks that
    /// the root reads the CPU's MTRRs, with at most 16 variable ranges.
    pub(super) fn shadow(&self) -> Option<Shadow> {
        let maxphyaddr = u64::from(self.maxphyaddr);
        let mtrrs = Mtrrs::new(
            self.cap,
            self.def_type,
            self.fixed,
            self.variable,
            maxphyaddr,
        );
        assert_eq!(mtrrs.is_ok(), (32..=52).contains(&maxphyaddr));
        let shadow = Shadow {
            mtrrs: mtrrs.ok()?,
            maxphyaddr: self.maxphyaddr,
        };
        let cap = shadow.cap();
        assert_eq!(cap & CAP_VCNT, (self.cap & CAP_VCNT).min(16));
        assert_eq!(cap & !CAP_VCNT, self.cap & (CAP_FIX | CAP_WC));
        assert_eq!(shadow.mtrrs.read(DEF_TYPE), Some(self.def_type));
        let values = FIXED.into_iter().zip(self.fixed);
        for (msr, value) in values.chain(VARIABLE.into_iter().zip(self.variable)) {
            assert_eq!(shadow.mtrrs.read(msr), shadow.has(msr).then_some(value));
        }
        Some(shadow)
    }
}

impl Shadow {
    /// IA32_MTRRCAP, as the root reads it.
    fn cap(&self) -> u64 {
        self.mtrrs.read(MTRRCAP).expect("the root has IA32_MTRRCAP")
    }

    /// Whether the root has MTRR `msr`, by its IA32_MTRRCAP.
    fn has(&self, msr: u32) -> bool {
        let cap = self.cap();
        match msr {
            MTRRCAP | DEF_TYPE => true,
            0x200..=0x21f => u64::from((msr - 0x200) / 2) < cap & CAP_VCNT,
            _ => FIXED.contains(&msr) && cap & CAP_FIX != 0,
        }
    }

    /// Whether the root may write `value` to MTRR `msr`, by the SDM: no reserved bit, and memory
    /// types that the MTRRs can hold (UC, WT, WP, WB, and WC where IA32_MTRRCAP reports it).
    fn valid(&self, msr: u32, value: u64) -> bool {
        let cap = self.cap();
        let memory_type = |t: u64| matches!(t, 0 | 4 | 5 | 6) || (t == 1 && cap & CAP_WC != 0);
        let address = value >> self.maxphyaddr == 0;
        match msr {
            _ if !self.has(msr) => false,
            MTRRCAP => false,
            DEF_TYPE => value & !0xcff == 0 && memory_type(value & 0xff),
            0x200..=0x21f if msr.is_multiple_of(2) => {
                value & 0xf00 == 0 && address && memory_type(value & 0xff)
            }
            0x200..=0x21f => value & 0x7ff == 0 && address,
            _ => (0..8).all(|i| memory_type((value >> (8 * i)) & 0xff)),
        }
    }

    /// Checks the root's read (`value` is `None`) or write of `value` to MTRR `msr`.
    fn check(&mut self, msr: u32, value: Option<u64>) {
        assert_eq!(self.mtrrs.read(msr).is_some(), self.has(msr), "{msr:#x}");
        let Some(value) = value else {
            return;
        };
        let before = MTRRS.map(|m| self.mtrrs.read(m));
        let valid = self.valid(msr, value);
        let write = self.mtrrs.write(msr, value);
        for (m, old) in MTRRS.into_iter().zip(before) {
            let new = self.mtrrs.read(m);
            match write {
                Write::Changed if m == msr => {
                    assert_ne!(old, Some(value), "{m:#x}");
                    assert_eq!(new, Some(value), "{m:#x}");
                }
                Write::Unchanged if m == msr => assert_eq!((old, new), (Some(value), Some(value))),
                _ => assert_eq!(new, old, "{m:#x}"),
            }
        }
        assert_eq!(write != Write::Gp, valid, "{msr:#x} {value:#x}");
    }
}

/// Checks the root's read (`value` is `None`) or write of `value` to MSR `msr`, on a CPU whose
/// MSRs are `env`, with the root's shadow MTRRs `shadow`, if hv could make them.
pub(super) fn check(msr: u32, value: Option<u64>, env: &Env, shadow: Option<&mut Shadow>) {
    let write = value.is_some();
    let config = env.config();
    let kind = msr::kind(msr, write, &config);
    assert_eq!(
        msr::exits(msr, write, &config),
        kind != Kind::Native,
        "{msr:#x}"
    );
    if msr == 0x48 {
        let expected = if env.spec_ctrl {
            Kind::Native
        } else {
            Kind::Gp
        };
        assert_eq!(
            kind, expected,
            "IA32_SPEC_CTRL follows whether hv switches it"
        );
    }
    // The vendor's table, read with a scan of the target's own: what the row that lists the MSR,
    // if any, says of this direction.
    let table: &[(u32, u32, Kind, Kind)] = if env.amd { &AMD } else { &TABLE };
    let row = table
        .iter()
        .find(|&&(first, last, ..)| (first..=last).contains(&msr));
    let listed = row.map(|&(_, _, read, written)| if write { written } else { read });
    if listed.is_none() || (0x480..=0x493).contains(&msr) {
        assert_eq!(kind, Kind::Gp, "{msr:#x}");
    }
    let outcome = (kind != Kind::Native).then(|| msr::handle(msr, value, &env.env(), &config));
    let or_gp = |allowed: bool, answer: Outcome| if allowed { answer } else { Outcome::Gp };
    let (amd, intel) = (env.amd, !env.amd);
    let expected = match (msr, value) {
        (0x3a, None) if intel => {
            let kept = env.feature_control & !(FEATURE_CONTROL_LOCK | FEATURE_CONTROL_HIDDEN);
            Outcome::Value(kept | FEATURE_CONTROL_LOCK)
        }
        (0x10a, None) => {
            let kept = env.arch_capabilities & !(ARCH_CAPABILITIES_HIDDEN | XAPIC_DISABLE);
            Outcome::Value(kept | XAPIC_DISABLE)
        }
        (0xcf, None) if intel => match env.core_capabilities {
            Some(capabilities) => Outcome::Value(capabilities & !CORE_CAPABILITIES_HIDDEN),
            None => Outcome::Gp,
        },
        (0xbd, None) => Outcome::Value(LEGACY_XAPIC_DISABLED),
        // IA32_FEATURE_CONTROL, the capability MSRs, and IA32_MTRRCAP are read-only to the root.
        (0x3a | 0x10a | 0xcf | 0xbd | MTRRCAP, Some(_)) => Outcome::Gp,
        (0x1b, Some(v)) => or_gp((v ^ env.apic_base) & !APIC_BASE_BSP == 0, Outcome::Done),
        (0x79, Some(_)) if intel => Outcome::Done,
        (0x1d9, Some(v)) => {
            let allowed = if amd {
                DEBUGCTL_BTF
            } else {
                DEBUGCTL_ALLOWED & env.debugctl
            };
            or_gp(v & !allowed == 0, Outcome::DebugCtl(v))
        }
        (0x1a0, Some(v)) if intel => {
            let kept = (v ^ env.misc_enable) & MISC_ENABLE_FIXED == 0;
            or_gp(kept, Outcome::WriteMsr(v))
        }
        (0xda0, Some(v)) => {
            let reported = env.xss.is_some_and(|states| v & !states == 0);
            or_gp(reported, Outcome::WriteMsr(v))
        }
        (0x830, Some(_)) => Outcome::Icr,
        // hv intercepts only the writes of these: IA32_APIC_BASE, microcode loads,
        // IA32_MISC_ENABLE, IA32_DEBUGCTL, IA32_XSS, and the ICR. Their reads stay native.
        (0x1b | 0x1d9 | 0xda0 | 0x830, None) => {
            assert_eq!(outcome, None, "{msr:#x}");
            return;
        }
        (0x79 | 0x1a0, None) if intel => {
            assert_eq!(outcome, None, "{msr:#x}");
            return;
        }
        _ if MTRRS.contains(&msr) => Outcome::Mtrr,
        // IA32_SPEC_CTRL is the root's own where hv switches it, and denied elsewhere.
        (0x48, _) => {
            let expected = (!env.spec_ctrl).then_some(Outcome::Gp);
            assert_eq!(outcome, expected, "{msr:#x}");
            return;
        }
        // The x2APIC TPR's writes on AMD: hv makes them for the root under another hypervisor but
        // KVM, and they're the root's own elsewhere.
        (0x808, Some(v)) if amd => {
            let expected = env.forward_tpr.then_some(Outcome::WriteMsr(v));
            assert_eq!(outcome, expected, "{msr:#x}");
            return;
        }
        // AMD's MSRs that hv owns or seals: the writes that Linux makes without checking for #GP
        // are dropped, and the others raise #GP, as do the microcode loader's reads.
        (0xc001_0010 | 0xc001_0015 | 0xc001_001f | 0xc001_0020, Some(_)) if amd => Outcome::Done,
        (0xc001_001a | 0xc001_001d, Some(_)) | (0xc001_0020, None) if amd => Outcome::Gp,
        // The P-states' definitions and RAPL's counters are read-only to the root.
        (0xc001_0064..=0xc001_006b | 0xc001_0299..=0xc001_029b, Some(_)) if amd => Outcome::Gp,
        (_, Some(v)) if amd && event_select(msr) => or_gp(v & HOST_ONLY == 0, Outcome::WriteMsr(v)),
        (_, None) if amd && forwarded(msr, false) => Outcome::ReadMsr,
        (_, Some(v)) if amd && forwarded(msr, true) => Outcome::WriteMsr(v),
        _ => {
            // Every other MSR is the root's own or denied, exactly as its row says, and an MSR
            // that no row lists is denied. A row with a handler that the model doesn't name fails.
            let native = listed == Some(Kind::Native);
            let expected = (!native).then_some(Outcome::Gp);
            assert_eq!(outcome, expected, "{msr:#x}: {listed:?}");
            return;
        }
    };
    assert_eq!(outcome, Some(expected), "{msr:#x}");
    if let (Outcome::Mtrr, Some(shadow)) = (expected, shadow) {
        shadow.check(msr, value);
    }
}

/// AMD's event selects: the legacy ones, C001_0000H to C001_0003H, and the core ones, the even
/// MSRs of C001_0200H to C001_020BH.
fn event_select(msr: u32) -> bool {
    matches!(msr, 0xc001_0000..=0xc001_0003)
        || (matches!(msr, 0xc001_0200..=0xc001_020b) && msr.is_multiple_of(2))
}

/// Whether hv reads (or writes, if `write`) AMD's MSR `msr` for the root, as root-partition.md
/// lists them: the SMCA banks, the counters, the P-states' control, and CPPC both ways; and the
/// event selects, SYSCFG, HWCR, TOP_MEM, TOP_MEM2, NB_CFG, the P-states' definitions, and RAPL's
/// counters for reads only.
fn forwarded(msr: u32, write: bool) -> bool {
    let counter = matches!(msr, 0xc001_0200..=0xc001_020b) && !msr.is_multiple_of(2);
    let both = counter
        || matches!(
            msr,
            0xc000_2000..=0xc000_23ff
                | 0xc001_0004..=0xc001_0007
                | 0xc001_0061..=0xc001_0063
                | 0xc001_02b0..=0xc001_02b5
        );
    let read = event_select(msr)
        || matches!(
            msr,
            0xc001_0010
                | 0xc001_0015
                | 0xc001_001a
                | 0xc001_001d
                | 0xc001_001f
                | 0xc001_0064..=0xc001_006b
                | 0xc001_0299..=0xc001_029b
        );
    both || (!write && read)
}
