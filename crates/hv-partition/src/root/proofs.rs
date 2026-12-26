// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's policies as hv-spec's intercepts, and why they confine the root (T3).
//!
//! `intercepts` describes the MSR, control-register, instruction, and port policies as
//! `hv_spec::intercepts::RootIntercepts`, with what boot found about the platform's sleep
//! registers and the MSR policy's `Config`. `lemma_confines` proves that the description meets
//! `confines` under the backend that hv drives on the `Config`'s vendor's processors, VMX on
//! Intel's and SVM on AMD's, whatever the rest of the `Config`. The other lemmas prove that the
//! policies do what each handling says: `lemma_handled` for the MSRs, and `lemma_policed`,
//! `lemma_refused`, `lemma_string`, and `lemma_config_hidden` for the ports.

use vstd::prelude::*;

use hv_spec::intercepts::{self, Answer, MsrHandling, RootIntercepts};
use hv_spec::state::Backend;

use super::exits::{Effect, Exit, spec_decide};
use super::msr::spec::{handle, kind, lookup, resolve};
use super::msr::{AMD, Config, Env, Kind, Outcome, TABLE, Vendor};
use super::{cpuid, cr, io, msr};

verus! {

/// The handling that hv-spec gives each kind of the MSR policy's answers.
pub open spec fn handling(k: Kind) -> MsrHandling {
    match k {
        Kind::Native | Kind::Forward => MsrHandling::Native,
        Kind::DebugCtl => MsrHandling::Checked { forbidden: !msr::DEBUGCTL_ALLOWED },
        Kind::DebugCtlBtf => MsrHandling::Checked { forbidden: !msr::DEBUGCTL_BTF },
        Kind::PerfEvtSel => MsrHandling::Checked { forbidden: msr::HOST_ONLY },
        Kind::Xss => MsrHandling::Checked { forbidden: !(cpuid::XSS_VISIBLE as u64) },
        Kind::MiscEnable => MsrHandling::Pinned { mask: msr::MISC_ENABLE_FIXED },
        Kind::Mtrr => MsrHandling::Shadowed,
        Kind::Icr => MsrHandling::Ipi,
        _ => MsrHandling::Contained,
    }
}

/// The MSR table of vendor `vendor`'s processors.
pub open spec fn table_of(vendor: Vendor) -> Seq<(u32, u32, Kind, Kind)> {
    match vendor {
        Vendor::Intel => TABLE@,
        Vendor::Amd => AMD@,
    }
}

/// The backend that hv drives on vendor `vendor`'s processors: VMX on Intel's, SVM on AMD's.
pub open spec fn backend(vendor: Vendor) -> Backend {
    match vendor {
        Vendor::Intel => Backend::Vmx,
        Vendor::Amd => Backend::Svm,
    }
}

/// IA32_EFER's SVME bit (AMD64 APM Vol. 2 §15.4), which hv owns under SVM. hv-svm's MSRPM
/// intercepts every access to IA32_EFER, whatever the MSR policy says (`hv_svm::filter::spec::
/// guarded`), and the backend completes the accesses that the policy lets run natively against the
/// VMCB's EFER. It keeps SVME set there while the root reads and writes its own bit
/// (docs/architecture/svm-control-blocks.md, "EFER.SVME"), as hv-svm proves
/// (`hv_svm::exits::msr::complete`).
pub spec const EFER_SVME: u64 = 0x1000;

/// The ranges of MSR table `t`, with hv-spec's handlings under `config`.
pub open spec fn ranges(t: Seq<(u32, u32, Kind, Kind)>, config: Config) -> Seq<
    (nat, nat, MsrHandling, MsrHandling),
>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        seq![
            (
                t[0].0 as nat,
                t[0].1 as nat,
                handling(resolve(t[0].2, config)),
                handling(resolve(t[0].3, config)),
            ),
        ] + ranges(t.drop_first(), config)
    }
}

/// PM1 control register `r`, if there is one, with the sleep type `s5` that hv lets through it.
pub open spec fn pm1(r: Option<io::Pm1>, s5: Option<u8>) -> Seq<intercepts::Pm1> {
    match r {
        Some(b) => seq![
            intercepts::Pm1 {
                port: b.port as nat,
                len: b.len as nat,
                s5: match s5 {
                    Some(t) => Some(t as nat),
                    None => None,
                },
            },
        ],
        None => Seq::empty(),
    }
}

/// The S5 sleep types of PM1a and PM1b that port policy `c` lets through.
pub open spec fn s5(c: io::Config) -> (Option<u8>, Option<u8>) {
    match c.s5 {
        Some(s5) => (Some(s5.0), Some(s5.1)),
        None => (None, None),
    }
}

/// Port policy `c` polices every one of the platform's PM1 control registers `pm1s`: each is one of
/// the policy's, with the sleep type of S5 as the only one that hv lets through it.
pub open spec fn polices(c: io::Config, pm1s: Seq<intercepts::Pm1>) -> bool {
    forall|k: int|
        #![trigger pm1s[k]]
        0 <= k < pm1s.len() ==> (pm1(c.pm1a, s5(c).0) + pm1(c.pm1b, s5(c).1)).contains(pm1s[k])
}

/// The SMI command port that port policy `c` polices, if any, with the S4BIOS request that hv
/// drops there.
pub open spec fn smi(c: io::Config) -> Option<intercepts::Smi> {
    match c.smi {
        Some(s) => Some(intercepts::Smi { port: s.port as nat, s4bios: s.s4bios as nat }),
        None => None,
    }
}

/// The PCI functions whose configuration spaces port policy `c` hides, by DeviceID.
pub open spec fn hidden(c: io::Config) -> Seq<nat> {
    c.hidden@.map_values(|d: u16| d as nat)
}

/// The root's intercepts as hv-spec describes them, under the backend of `config.vendor`'s
/// processors: that vendor's MSR table, the CR4 bits that hv owns (CR4.CET among them under SVM,
/// where v0 hides CET: `cr::spec::cr4_mask(true)`), CR0.NW, which hv never sets for the root
/// (`cr::proofs::lemma_cr0_write_exits` and `lemma_cr0_nw`), so the processor's stays as clear as
/// boot left it, the exit decisions (`lemma_answers`), and port policy `c`, with what boot found
/// about the platform's sleep registers: the PM1 control registers that the FADT names (`pm1s`),
/// each with the sleep type that the DSDT gives S5 there, whether they're its only ones
/// (`pm1_only`), and the FADT's SMI command port and S4BIOS_REQ, with the IOMMUs that the IVRS
/// lists as PCI functions (`iommus`, by DeviceID on segment 0), and the MSR policy's `config`. The
/// SMI command port is zero where the FADT names none.
///
/// Both extensions' instructions raise #UD, other than their hypercall instructions, VMCALL and
/// VMMCALL, which hv-vp hands to the hypercall dispatcher (`Exit::Hypercall`). hv decides the exits
/// of the others, and of GETSEC, alike (`Exit::Vmx`, which hv-vp's dispatcher gives for hv-virt's
/// `VirtInstruction`), and of ENCLS, which hv-vmx reports as `VirtInstruction` too where the root's
/// VMCSs intercept it. hv-svm intercepts every SVM instruction and INVLPGB, as it intercepts INVD,
/// and each vendor's processors raise #UD for the other's. hv owns EFER.SVME under SVM
/// (`EFER_SVME`), and no EFER bit under VMX.
pub open spec fn intercepts(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
) -> RootIntercepts {
    RootIntercepts {
        msrs: ranges(table_of(config.vendor), config),
        msr_default: MsrHandling::Contained,
        cr4_owned: match config.vendor {
            Vendor::Intel => cr::CR4_OWNED,
            Vendor::Amd => cr::spec::cr4_mask(true),
        },
        cr0_clear: cr::CR0_NW,
        efer_owned: match config.vendor {
            Vendor::Intel => 0,
            Vendor::Amd => EFER_SVME,
        },
        vmx: Answer::Ud,
        getsec: Answer::Ud,
        svm: Answer::Ud,
        invd: Answer::Wbinvd,
        pm1: pm1s,
        pm1_only,
        smi_cmd,
        s4bios_req,
        smi: smi(c),
        iommus,
        hidden: hidden(c),
    }
}

/// The description's answers are the exit decisions'.
pub proof fn lemma_answers()
    ensures
        spec_decide(Exit::Vmx) == Effect::Ud,
        spec_decide(Exit::Getsec) == Effect::Ud,
        spec_decide(Exit::Invd) == Effect::Wbinvd,
{
}

/// hv-spec's lookup in the ranges of table `t` under `config` gives the handling of the kind that
/// the table's lookup gives, as `config` resolves it.
pub proof fn lemma_ranges(t: Seq<(u32, u32, Kind, Kind)>, config: Config, msr: u32, write: bool)
    ensures
        intercepts::msr_handling(ranges(t, config), MsrHandling::Contained, msr as nat, write)
            == handling(resolve(lookup(t, msr, write), config)),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(ranges(t, config).drop_first() =~= ranges(t.drop_first(), config));
        lemma_ranges(t.drop_first(), config, msr, write);
    }
}

/// hv contains every write to a sealed MSR, whatever the MSR policy's `config`. Intel's table
/// virtualizes or hides Intel's sealed MSRs and lists none of AMD's. AMD's table virtualizes
/// IA32_APIC_BASE, drops or refuses the writes to the MSRs that hv owns, and lists none of the
/// others.
proof fn lemma_sealed(msr: nat, config: Config)
    requires
        intercepts::sealed(msr),
    ensures
        intercepts::msr_handling(
            ranges(table_of(config.vendor), config),
            MsrHandling::Contained,
            msr,
            true,
        ) is Contained,
{
    let m = msr as u32;
    lemma_ranges(table_of(config.vendor), config, m, true);
    match config.vendor {
        Vendor::Intel => {
            if msr == 0x1b || msr == 0x3a || msr == 0x79 || 0x982 <= msr <= 0x984 {
                msr::proofs::lemma_virtualized(m, true);
            } else if msr >= 0xc000_0000 {
                msr::proofs::lemma_amd(m, true);
            } else {
                msr::proofs::lemma_hidden(m, true);
            }
        },
        Vendor::Amd => {
            if msr == 0x1b {
                msr::proofs::lemma_amd_virtualized(m, true);
            } else if msr == 0xc001_0010 || 0xc001_0016 <= msr <= 0xc001_001a || msr == 0xc001_001d
                || 0xc001_001f <= msr <= 0xc001_0020 || 0xc001_0111 <= msr <= 0xc001_011b {
                msr::proofs::lemma_amd_owned(m);
            } else {
                msr::proofs::lemma_amd_hidden(m, true);
            }
        },
    }
}

/// hv keeps the bits that hv-spec pins, whatever the MSR policy's `config`. On Intel's processors,
/// IA32_MISC_ENABLE keeps them through its pinned handling, and hv contains every write to AMD's
/// MSRs, which Intel's table doesn't list. On AMD's, hv contains every write to them: AMD's table
/// doesn't list IA32_MISC_ENABLE, and it drops or refuses the writes to the MSRs that hv owns.
proof fn lemma_pinned(msr: nat, config: Config)
    requires
        intercepts::pinned(msr) != 0,
    ensures
        intercepts::pins(
            intercepts::msr_handling(
                ranges(table_of(config.vendor), config),
                MsrHandling::Contained,
                msr,
                true,
            ),
            intercepts::pinned(msr),
        ),
{
    let m = msr as u32;
    lemma_ranges(table_of(config.vendor), config, m, true);
    match config.vendor {
        Vendor::Intel => {
            if msr == intercepts::IA32_MISC_ENABLE {
                msr::proofs::lemma_virtualized(m, true);
                assert(msr::MISC_ENABLE_FIXED & intercepts::MISC_ENABLE_PINNED
                    == intercepts::MISC_ENABLE_PINNED) by (compute);
            } else {
                msr::proofs::lemma_amd(m, true);
            }
        },
        Vendor::Amd => {
            if msr == intercepts::IA32_MISC_ENABLE {
                msr::proofs::lemma_amd_hidden(m, true);
            } else {
                msr::proofs::lemma_amd_owned(m);
            }
        },
    }
}

/// The root's intercepts confine it (T3) under the backend of `config.vendor`'s processors, on a
/// platform whose PM1 control registers, `pm1s`, are its only sleep registers, and are all the port
/// policy's, each with the byte that holds SLP_EN, whose SMI command port, if its FADT names one,
/// the port policy polices against the FADT's S4BIOS request, and whose IOMMUs that are PCI
/// functions, `iommus`, the port policy hides, whatever the rest of the MSR policy's `config`.
pub proof fn lemma_confines(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
)
    requires
        c.pm1a matches Some(b) ==> b.len >= 2,
        c.pm1b matches Some(b) ==> b.len >= 2,
        polices(c, pm1s),
        smi_cmd != 0 ==> (c.smi matches Some(s) && s.port as nat == smi_cmd && s.s4bios as nat
            == s4bios_req),
        forall|k: int|
            #![trigger iommus[k]]
            0 <= k < iommus.len() ==> hidden(c).contains(iommus[k]),
    ensures
        intercepts::confines(
            intercepts(c, pm1s, true, smi_cmd, s4bios_req, iommus, config),
            backend(config.vendor),
        ),
{
    reveal(intercepts::confines);
    let i = intercepts(c, pm1s, true, smi_cmd, s4bios_req, iommus, config);
    let t = table_of(config.vendor);
    assert forall|k: int| #![trigger i.pm1[k]] 0 <= k < i.pm1.len() implies i.pm1[k].len >= 2 by {
        lemma_policed_by(c, pm1s, k);
    }
    assert forall|msr: nat| #[trigger] intercepts::sealed(msr) implies i.msr(
        msr,
        true,
    ) is Contained by {
        lemma_sealed(msr, config);
    }
    assert forall|msr: nat| #[trigger] intercepts::mtrr(msr) implies i.msr(msr, true) is Contained
        || i.msr(msr, true) is Shadowed by {
        lemma_ranges(t, config, msr as u32, true);
        match config.vendor {
            Vendor::Intel => msr::proofs::lemma_virtualized(msr as u32, true),
            Vendor::Amd => msr::proofs::lemma_amd_virtualized(msr as u32, true),
        }
    }
    assert forall|msr: nat| #[trigger] intercepts::pinned(msr) != 0 implies intercepts::pins(
        i.msr(msr, true),
        intercepts::pinned(msr),
    ) by {
        lemma_pinned(msr, config);
    }
    match config.vendor {
        Vendor::Intel => msr::proofs::lemma_virtualized(0, true),
        Vendor::Amd => msr::proofs::lemma_amd_virtualized(0, true),
    }
    lemma_ranges(t, config, 0x830, true);
    lemma_ranges(t, config, 0x1d9, true);
    lemma_ranges(t, config, 0xda0, true);
    assert(!msr::DEBUGCTL_ALLOWED & intercepts::DEBUGCTL_BTS == intercepts::DEBUGCTL_BTS)
        by (compute);
    assert(!msr::DEBUGCTL_BTF & intercepts::DEBUGCTL_BTS == intercepts::DEBUGCTL_BTS) by (compute);
    assert(!(cpuid::XSS_VISIBLE as u64) & intercepts::XSS_PT == intercepts::XSS_PT) by (compute);
    assert(cr::CR4_OWNED & intercepts::CR4_CONFINED == intercepts::CR4_CONFINED) by (compute);
    assert(cr::spec::cr4_mask(true) & intercepts::CR4_CET == intercepts::CR4_CET) by (compute);
    assert(cr::CR0_NW & intercepts::CR0_CONFINED == intercepts::CR0_CONFINED) by (compute);
    assert(EFER_SVME & intercepts::EFER_CONFINED == intercepts::EFER_CONFINED) by (compute);
}

/// The platform's PM1 control register `k` is the port policy's PM1a or its PM1b.
proof fn lemma_policed_by(c: io::Config, pm1s: Seq<intercepts::Pm1>, k: int)
    requires
        polices(c, pm1s),
        0 <= k < pm1s.len(),
    ensures
        (c.pm1a is Some && pm1s[k] == pm1(c.pm1a, s5(c).0)[0]) || (c.pm1b is Some && pm1s[k] == pm1(
            c.pm1b,
            s5(c).1,
        )[0]),
{
    let (a, b) = (pm1(c.pm1a, s5(c).0), pm1(c.pm1b, s5(c).1));
    let j = choose|j: int| 0 <= j < (a + b).len() && (a + b)[j] == pm1s[k];
    if j < a.len() {
        assert((a + b)[j] == a[j]);
    } else {
        assert((a + b)[j] == b[j - a.len()]);
    }
}

/// The ports that hv-spec's `policed` names exit: the PM1 control registers' ports, the SMI
/// command port, and, while the port policy hides PCI functions, the configuration ports.
pub proof fn lemma_policed(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
    port: u16,
)
    requires
        polices(c, pm1s),
        intercepts::policed(
            intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config),
            port as nat,
        ),
    ensures
        io::spec::exits(port, c),
{
    let i = intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len;
        lemma_policed_by(c, pm1s, k);
    }
}

/// hv never forwards a write that hv-spec's `refused` says it must not: a sleep request other than
/// S5, or the S4BIOS request at the SMI command port. It drops the write, or raises #GP if the
/// access wraps past port FFFFh.
pub proof fn lemma_refused(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
    port: u16,
    size: u32,
    value: u32,
)
    requires
        size == 1 || size == 2 || size == 4,
        polices(c, pm1s),
        intercepts::refused(
            intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config),
            port as nat,
            size as nat,
            value,
        ),
    ensures
        ({
            let o = io::spec::handle(port, size, Some(value), false, c);
            &&& o == io::Outcome::Dropped || o == io::Outcome::Gp
            &&& port as int + size as int <= io::PORTS as int ==> o == io::Outcome::Dropped
        }),
{
    let i = intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config);
    assert(io::SLP_EN == 0x20 && io::SLP_TYP_SHIFT == 2) by (compute);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && intercepts::sleeps(i.pm1[k], port as nat, size as nat, value) {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && intercepts::sleeps(i.pm1[k], port as nat, size as nat, value);
        lemma_policed_by(c, pm1s, k);
        assert(io::spec::refused(c.pm1a, s5(c).0, port as int, size as int, value)
            || io::spec::refused(c.pm1b, s5(c).1, port as int, size as int, value));
    } else {
        assert(io::spec::s4bios(c.smi, port as int, size as int, value));
    }
}

/// No access of the root's to the SMI command port that hv-spec's `intercepts` names goes out but
/// as `io::Outcome::Smi`, which hv's glue makes while every CPU that runs hv has its registers in
/// memory (T2, #3123): hv never forwards it as the root issued it, and never leaves it to the
/// configuration lock, which would.
pub proof fn lemma_smi_command(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
    port: u16,
    size: u32,
    write: Option<u32>,
    string: bool,
)
    requires
        size == 1 || size == 2 || size == 4,
        intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config).smi matches Some(smi)
            && port <= smi.port < port + size,
    ensures
        ({
            let o = io::spec::handle(port, size, write, string, c);
            &&& o != io::Outcome::Forward && o != io::Outcome::Config
            &&& write is Some ==> o == io::Outcome::Smi || o == io::Outcome::Dropped || o
                == io::Outcome::Gp
        }),
{
}

/// String I/O that touches a port that hv-spec's `policed` names, `at`, raises #GP: hv never
/// forwards it.
pub proof fn lemma_string(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
    port: u16,
    size: u32,
    write: Option<u32>,
    at: nat,
)
    requires
        size == 1 || size == 2 || size == 4,
        polices(c, pm1s),
        port <= at < port + size,
        intercepts::policed(intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config), at),
    ensures
        io::spec::handle(port, size, write, true, c) == io::Outcome::Gp,
{
    let i = intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= at < i.pm1[k].port + i.pm1[k].len {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && i.pm1[k].port <= at < i.pm1[k].port + i.pm1[k].len;
        lemma_policed_by(c, pm1s, k);
    }
}

/// hv's glue never forwards a CONFIG_DATA access that hv-spec's `config_hidden` forbids: while
/// CONFIG_ADDRESS, `latch`, names a hidden function's configuration space, `io::config` reads all
/// ones or drops the write of any access that touches CONFIG_DATA.
pub proof fn lemma_config_hidden(
    c: io::Config,
    pm1s: Seq<intercepts::Pm1>,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    iommus: Seq<nat>,
    config: Config,
    latch: u32,
    port: u16,
    size: u32,
    write: Option<u32>,
)
    requires
        size == 1 || size == 2 || size == 4,
        io::spec::overlaps(port as int, size as int, io::CONFIG_DATA as int, 4),
        intercepts::config_hidden(
            intercepts(c, pm1s, pm1_only, smi_cmd, s4bios_req, iommus, config),
            latch,
        ),
    ensures
        io::spec::config(latch, port, size, write, c.hidden@) == match write {
            Some(_) => io::PciOutcome::Dropped,
            None => io::PciOutcome::Value(io::spec::ones(size)),
        },
{
    let n = ((latch >> 8u32) & 0xffff) as nat;
    let k = choose|k: int| 0 <= k < hidden(c).len() && hidden(c)[k] == n;
    assert(hidden(c)[k] == c.hidden@[k] as nat);
    assert((latch >> 8u32) & 0xffff <= 0xffff) by (bit_vector);
    assert(c.hidden@[k] == io::spec::function(latch));
    assert(c.hidden@.contains(io::spec::function(latch)));
    assert(io::CONFIG_ENABLE == 0x8000_0000) by (compute);
}

/// hv answers each of the root's MSR accesses that exit as its handling says: a contained access
/// writes no MSR; a checked write writes the root's value, to the MSR or to the guest's
/// IA32_DEBUGCTL, only without the forbidden bits; a pinned write writes the root's value only
/// with the pinned bits as they are; the MTRRs go to the shadow, and the ICR to hv's emulation.
/// The root's IA32_XSS states are the ones that its CPUID reports, within `XSS_VISIBLE`.
pub proof fn lemma_handled(msr: u32, value: Option<u64>, env: Env, config: Config)
    requires
        msr::spec::exits(msr, value is Some, config),
        env.xss matches Some(s) ==> s & !(cpuid::XSS_VISIBLE as u64) == 0,
    ensures
        ({
            let o = handle(msr, value, env, config);
            match handling(kind(msr, value is Some, config)) {
                MsrHandling::Contained => o is Value || o is Done || o is Gp,
                MsrHandling::Checked { forbidden } => o is Gp || (value matches Some(v) && v
                    & forbidden == 0 && (o == Outcome::WriteMsr(v) || o == Outcome::DebugCtl(v))),
                MsrHandling::Pinned { mask } => o is Gp || (value matches Some(v) && (v
                    ^ env.misc_enable) & mask == 0 && o == Outcome::WriteMsr(v)),
                MsrHandling::Shadowed => o == Outcome::Mtrr,
                MsrHandling::Ipi => o == Outcome::Icr,
                MsrHandling::Native => (value is None && o == Outcome::ReadMsr) || (
                value matches Some(v) && o == Outcome::WriteMsr(v)),
            }
        }),
{
    let visible = cpuid::XSS_VISIBLE as u64;
    if let Some(v) = value {
        if let Some(s) = env.xss {
            assert(v & !s == 0 && s & !visible == 0 ==> v & !visible == 0) by (bit_vector);
        }
        let m = env.misc_enable;
        assert((m ^ v) & msr::MISC_ENABLE_FIXED == 0 ==> (v ^ m) & msr::MISC_ENABLE_FIXED == 0)
            by (bit_vector);
        let taken = config.debugctl;
        assert(v & !(msr::DEBUGCTL_ALLOWED & taken) == 0 ==> v & !msr::DEBUGCTL_ALLOWED == 0)
            by (bit_vector);
    }
}

} // verus!
