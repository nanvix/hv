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
//!   change nothing; microcode loads are dropped; IA32_DEBUGCTL takes LBR and BTF only; an
//!   IA32_MISC_ENABLE write that changes a bit that hv depends on raises #GP; IA32_XSS takes only
//!   the states that the root's CPUID reports, and none without XSAVES; x2APIC ICR writes go to
//!   hv's INIT and SIPI emulation; every other access that exits raises #GP;
//! - the MTRRs: the root reads the CPU's MTRRs from boot, with at most 16 variable ranges; a write
//!   that the SDM allows, given the root's IA32_MTRRCAP and the CPU's MAXPHYADDR, changes the MTRR
//!   that it names and no other, and any other write raises #GP and changes nothing.

use arbitrary::Arbitrary;
use hv_partition::root::msr::{self, Kind, Outcome, TABLE};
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
/// ENERGY_FILTERING_CTL (11), MCU_ENUMERATION (16), and OVERCLOCKING_STATUS (23).
const XAPIC_DISABLE: u64 = 1 << 21;
const ARCH_CAPABILITIES_HIDDEN: u64 = (0b111 << 9) | (1 << 16) | (1 << 23);
/// IA32_CORE_CAPABILITIES' INTEGRITY_CAPABILITIES, which enumerates the in-field scan MSRs.
const CORE_CAPABILITIES_HIDDEN: u64 = 1 << 2;
/// IA32_XAPIC_DISABLE_STATUS' LEGACY_XAPIC_DISABLED: the x2APIC is locked.
const LEGACY_XAPIC_DISABLED: u64 = 1;
/// IA32_APIC_BASE's BSP flag, which a write may change: the processor ignores it.
const APIC_BASE_BSP: u64 = 1 << 8;
/// IA32_DEBUGCTL's LBR and BTF.
const DEBUGCTL_ALLOWED: u64 = 0b11;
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
    /// One of the MSRs of the policy's table: range `range`, mod the table's length, from its first
    /// MSR plus `offset`, mod the range's length.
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
                let (first, last, ..) = TABLE[usize::from(range) % TABLE.len()];
                first + offset % (last - first + 1)
            }
            Msr::Mtrr(n) => MTRRS[usize::from(n) % MTRRS.len()],
            Msr::Any(msr) => msr,
        }
    }
}

/// The CPU's MSRs that the policy reports or checks (`msr::Env`), and whether hv switches
/// IA32_SPEC_CTRL (`msr::Config`).
#[derive(Arbitrary, Debug, Clone, Copy, Default, PartialEq)]
pub(crate) struct Env {
    pub(crate) feature_control: u64,
    pub(crate) arch_capabilities: u64,
    pub(crate) core_capabilities: Option<u64>,
    pub(crate) misc_enable: u64,
    pub(crate) apic_base: u64,
    pub(crate) xss: Option<u64>,
    pub(crate) spec_ctrl: bool,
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
            vendor: msr::Vendor::Intel,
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
    // The policy's table, read with a scan of the target's own: what the row that lists the MSR,
    // if any, says of this direction.
    let row = TABLE
        .iter()
        .find(|&&(first, last, ..)| (first..=last).contains(&msr));
    let listed = row.map(|&(_, _, read, written)| if write { written } else { read });
    if listed.is_none() || (0x480..=0x493).contains(&msr) {
        assert_eq!(kind, Kind::Gp, "{msr:#x}");
    }
    let outcome = (kind != Kind::Native).then(|| msr::handle(msr, value, &env.env(), &config));
    let or_gp = |allowed: bool, answer: Outcome| if allowed { answer } else { Outcome::Gp };
    let expected = match (msr, value) {
        (0x3a, None) => {
            let kept = env.feature_control & !(FEATURE_CONTROL_LOCK | FEATURE_CONTROL_HIDDEN);
            Outcome::Value(kept | FEATURE_CONTROL_LOCK)
        }
        (0x10a, None) => {
            let kept = env.arch_capabilities & !(ARCH_CAPABILITIES_HIDDEN | XAPIC_DISABLE);
            Outcome::Value(kept | XAPIC_DISABLE)
        }
        (0xcf, None) => match env.core_capabilities {
            Some(capabilities) => Outcome::Value(capabilities & !CORE_CAPABILITIES_HIDDEN),
            None => Outcome::Gp,
        },
        (0xbd, None) => Outcome::Value(LEGACY_XAPIC_DISABLED),
        // IA32_FEATURE_CONTROL, the capability MSRs, and IA32_MTRRCAP are read-only to the root.
        (0x3a | 0x10a | 0xcf | 0xbd | MTRRCAP, Some(_)) => Outcome::Gp,
        (0x1b, Some(v)) => or_gp((v ^ env.apic_base) & !APIC_BASE_BSP == 0, Outcome::Done),
        (0x79, Some(_)) => Outcome::Done,
        (0x1d9, Some(v)) => or_gp(v & !DEBUGCTL_ALLOWED == 0, Outcome::DebugCtl(v)),
        (0x1a0, Some(v)) => {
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
        (0x1b | 0x79 | 0x1a0 | 0x1d9 | 0xda0 | 0x830, None) => {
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
