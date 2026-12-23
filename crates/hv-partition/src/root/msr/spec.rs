// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// What table `t` says about a read (or write, if `write`) of `msr`: its first range that holds
/// `msr` decides, and #GP if none does.
pub open spec fn lookup(t: Seq<(u32, u32, Kind, Kind)>, msr: u32, write: bool) -> Kind
    decreases t.len(),
{
    if t.len() == 0 {
        Kind::Gp
    } else if t[0].0 <= msr <= t[0].1 {
        if write {
            t[0].3
        } else {
            t[0].2
        }
    } else {
        lookup(t.drop_first(), msr, write)
    }
}

/// The ranges of `t` are nonempty, in increasing order, and disjoint.
pub open spec fn sorted(t: Seq<(u32, u32, Kind, Kind)>) -> bool
    decreases t.len(),
{
    t.len() == 0 || (t[0].0 <= t[0].1 && (t.len() == 1 || t[0].1 < t[1].0) && sorted(
        t.drop_first(),
    ))
}

/// What Intel's table says about the root's read (or write, if `write`) of MSR `msr`.
pub open spec fn table(msr: u32, write: bool) -> Kind {
    lookup(TABLE@, msr, write)
}

/// What AMD's table says about the root's read (or write, if `write`) of MSR `msr`.
pub open spec fn amd_table(msr: u32, write: bool) -> Kind {
    lookup(AMD@, msr, write)
}

/// What vendor `vendor`'s table says about the root's read (or write, if `write`) of MSR `msr`.
pub open spec fn vendor_table(msr: u32, write: bool, vendor: Vendor) -> Kind {
    match vendor {
        Vendor::Intel => table(msr, write),
        Vendor::Amd => amd_table(msr, write),
    }
}

/// What hv does with an access of the kind `k` that the table gives, under `config`: the table's
/// IA32_SPEC_CTRL is native where hv switches it, and #GP elsewhere; AMD's table's x2APIC TPR
/// writes are forwarded where hv makes them for the root, and native elsewhere.
pub open spec fn resolve(k: Kind, config: Config) -> Kind {
    if k == Kind::SpecCtrl {
        if config.spec_ctrl {
            Kind::Native
        } else {
            Kind::Gp
        }
    } else if k == Kind::Tpr {
        if config.forward_tpr {
            Kind::Forward
        } else {
            Kind::Native
        }
    } else {
        k
    }
}

/// What hv does with the root's read (or write, if `write`) of MSR `msr`, under `config`: what its
/// vendor's table says.
pub open spec fn kind(msr: u32, write: bool, config: Config) -> Kind {
    resolve(vendor_table(msr, write, config.vendor), config)
}

/// The root's MSR accesses that exit to hv under `config`: all but the native ones.
pub open spec fn exits(msr: u32, write: bool, config: Config) -> bool {
    kind(msr, write, config) != Kind::Native
}

/// What hv does with the root's read (`value` is `None`) or write of `value` to MSR `msr`, which
/// exits:
/// - IA32_FEATURE_CONTROL reads are locked, without VMX, SENTER, or SGX enabled; writes to it, as
///   to IA32_ARCH_CAPABILITIES and IA32_XAPIC_DISABLE_STATUS, raise #GP, since they're locked or
///   read-only;
/// - IA32_ARCH_CAPABILITIES reads enumerate IA32_XAPIC_DISABLE_STATUS, which reads as the x2APIC
///   locked, and neither they nor IA32_CORE_CAPABILITIES reads enumerate MSRs that the root can't
///   use; writes to IA32_CORE_CAPABILITIES raise #GP, as it's read-only, and so do its reads where
///   the CPU lacks it;
/// - an IA32_APIC_BASE write is accepted, and changes nothing, only if it keeps everything but the
///   BSP flag: leaving x2APIC mode raises #GP, as on a locked x2APIC, and so does moving the APIC;
/// - microcode loads are dropped;
/// - IA32_DEBUGCTL takes LBR, BTF, and the freezes of the branch records on a counter's overflow
///   and of the counters in SMM only, and of those only what every CPU takes (`Config::debugctl`),
///   in the guest's IA32_DEBUGCTL; on AMD, BTF only;
/// - IA32_MISC_ENABLE takes writes that keep its bits that hv depends on, and hv writes it;
/// - IA32_XSS takes the states that the root's CPUID reports only, and hv writes it; if the view
///   reports no XSAVES, the root has no IA32_XSS, and writes raise #GP;
/// - AMD's forwarded MSRs are read and written by hv, and so are its event selects, except a write
///   that sets HostOnly, and the x2APIC TPR's writes where hv makes them for the root; writes to
///   AMD's MSRs that hv owns or seals but Linux writes are dropped;
/// - the MTRRs and the ICR go to their handlers, and any other access raises #GP, IA32_SPEC_CTRL's
///   included, where hv doesn't switch it (`resolve`).
pub open spec fn handle(msr: u32, value: Option<u64>, env: Env, config: Config) -> Outcome {
    match (kind(msr, value is Some, config), value) {
        (Kind::FeatureControl, _) => Outcome::Value(
            (env.feature_control & !FEATURE_CONTROL_HIDDEN) | FEATURE_CONTROL_LOCK,
        ),
        (Kind::ArchCapabilities, _) => Outcome::Value(
            (env.arch_capabilities & !ARCH_CAPABILITIES_HIDDEN) | XAPIC_DISABLE,
        ),
        (Kind::CoreCapabilities, _) => if env.core_capabilities is Some {
            Outcome::Value(env.core_capabilities->0 & !CORE_CAPABILITIES_HIDDEN)
        } else {
            Outcome::Gp
        },
        (Kind::XapicDisableStatus, _) => Outcome::Value(LEGACY_XAPIC_DISABLED),
        (Kind::ApicBase, Some(v)) if (env.apic_base ^ v) & !APIC_BASE_BSP == 0 => Outcome::Done,
        (Kind::MicrocodeUpdate, _) => Outcome::Done,
        (Kind::DebugCtl, Some(v)) if v & !(DEBUGCTL_ALLOWED & config.debugctl)
            == 0 => Outcome::DebugCtl(v),
        (Kind::DebugCtlBtf, Some(v)) if v & !DEBUGCTL_BTF == 0 => Outcome::DebugCtl(v),
        (Kind::MiscEnable, Some(v)) if ((env.misc_enable ^ v) & MISC_ENABLE_FIXED)
            == 0 => Outcome::WriteMsr(v),
        (Kind::Xss, Some(v)) if env.xss is Some && v & !env.xss->0 == 0 => Outcome::WriteMsr(v),
        (Kind::Forward, None) => Outcome::ReadMsr,
        (Kind::Forward, Some(v)) => Outcome::WriteMsr(v),
        (Kind::PerfEvtSel, Some(v)) if v & HOST_ONLY == 0 => Outcome::WriteMsr(v),
        (Kind::Dropped, Some(_)) => Outcome::Done,
        (Kind::Mtrr, _) => Outcome::Mtrr,
        (Kind::Icr, _) => Outcome::Icr,
        _ => Outcome::Gp,
    }
}

/// No range of `t` holds an MSR in `lo..=hi`.
pub open spec fn avoids(t: Seq<(u32, u32, Kind, Kind)>, lo: u32, hi: u32) -> bool
    decreases t.len(),
{
    t.len() == 0 || ((t[0].1 < lo || hi < t[0].0) && avoids(t.drop_first(), lo, hi))
}

/// The first range of `t` that meets `lo..=hi` holds all of it, with kinds `read` and `written`.
pub open spec fn decides(
    t: Seq<(u32, u32, Kind, Kind)>,
    lo: u32,
    hi: u32,
    read: Kind,
    written: Kind,
) -> bool
    decreases t.len(),
{
    t.len() > 0 && if t[0].1 < lo || hi < t[0].0 {
        decides(t.drop_first(), lo, hi, read, written)
    } else {
        t[0].0 <= lo && hi <= t[0].1 && t[0].2 == read && t[0].3 == written
    }
}

} // verus!
