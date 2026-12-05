// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's policies as hv-spec's intercepts, and why they confine the root (T3).
//!
//! `intercepts` describes the MSR, control-register, instruction, and port policies as
//! `hv_spec::intercepts::RootIntercepts`, with what boot found about the platform's sleep
//! registers and the MSR policy's `Config`. `lemma_confines` proves that the description meets
//! `confines` under VMX, whatever the `Config`. The other lemmas prove that the policies do what
//! each handling says: `lemma_handled` for the MSRs, and `lemma_policed`, `lemma_refused`, and
//! `lemma_string` for the ports.

use vstd::prelude::*;

use hv_spec::intercepts::{self, Answer, MsrHandling, RootIntercepts};
use hv_spec::state::Backend;

use super::exits::{Effect, Exit, spec_decide};
use super::msr::spec::{handle, kind, lookup, resolve};
use super::msr::{Config, Env, Kind, Outcome, TABLE};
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

/// The SMI command port that port policy `c` polices, if any, with the S4BIOS request that hv
/// drops there.
pub open spec fn smi(c: io::Config) -> Option<intercepts::Smi> {
    match c.smi {
        Some(s) => Some(intercepts::Smi { port: s.port as nat, s4bios: s.s4bios as nat }),
        None => None,
    }
}

/// The root's intercepts as hv-spec describes them, under VMX: Intel's MSR table, the CR4 bits that
/// hv owns, CR0.NW, which hv never sets for the root (`cr::proofs::lemma_cr0_write_exits` and
/// `lemma_cr0_nw`), so the processor's stays as clear as boot left it, the exit decisions
/// (`lemma_answers`), and port policy `c`, with what boot found about the platform's sleep
/// registers: whether the PM1 control registers are its only ones (`pm1_only`), and the FADT's SMI
/// command port and S4BIOS_REQ, and the MSR policy's `config`. The SMI command port is zero where
/// the FADT names none, as on a hardware-reduced platform, whose OSPM ignores SMI_CMD (ACPI 6.5
/// §5.2.9). hv owns no EFER bit under VMX, and the SVM instructions raise #UD on processors with
/// VMX.
pub open spec fn intercepts(
    c: io::Config,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    config: Config,
) -> RootIntercepts {
    RootIntercepts {
        msrs: ranges(TABLE@, config),
        msr_default: MsrHandling::Contained,
        cr4_owned: cr::CR4_OWNED,
        cr0_clear: cr::CR0_NW,
        efer_owned: 0,
        vmx: Answer::Ud,
        getsec: Answer::Ud,
        svm: Answer::Ud,
        invd: Answer::Wbinvd,
        pm1: pm1(c.pm1a, s5(c).0) + pm1(c.pm1b, s5(c).1),
        pm1_only,
        smi_cmd,
        s4bios_req,
        smi: smi(c),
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

/// hv contains every write to a sealed MSR, whatever the MSR policy's `config`.
proof fn lemma_sealed(msr: nat, config: Config)
    requires
        intercepts::sealed(msr),
    ensures
        intercepts::msr_handling(
            ranges(TABLE@, config),
            MsrHandling::Contained,
            msr,
            true,
        ) is Contained,
{
    let m = msr as u32;
    lemma_ranges(TABLE@, config, m, true);
    if msr == 0x1b || msr == 0x3a || msr == 0x79 || msr == 0x982 {
        msr::proofs::lemma_virtualized(m, true);
    } else if msr >= 0xc000_0000 {
        msr::proofs::lemma_amd(m, true);
    } else {
        msr::proofs::lemma_hidden(m, true);
    }
}

/// hv keeps the bits that hv-spec pins, whatever the MSR policy's `config`: IA32_MISC_ENABLE's
/// through its pinned handling, and AMD's, whose MSRs the table doesn't list, by containing every
/// write to them.
proof fn lemma_pinned(msr: nat, config: Config)
    requires
        intercepts::pinned(msr) != 0,
    ensures
        intercepts::pins(
            intercepts::msr_handling(ranges(TABLE@, config), MsrHandling::Contained, msr, true),
            intercepts::pinned(msr),
        ),
{
    let m = msr as u32;
    lemma_ranges(TABLE@, config, m, true);
    if msr == intercepts::IA32_MISC_ENABLE {
        msr::proofs::lemma_virtualized(m, true);
        assert(msr::MISC_ENABLE_FIXED & intercepts::MISC_ENABLE_PINNED
            == intercepts::MISC_ENABLE_PINNED) by (compute);
    } else {
        msr::proofs::lemma_amd(m, true);
    }
}

/// The root's intercepts confine it (T3) under VMX, on a platform whose PM1 control registers are
/// its only sleep registers, each with the byte that holds SLP_EN, and whose SMI command port, if
/// its FADT names one, the port policy polices against the FADT's S4BIOS request, whatever the
/// MSR policy's `config`.
pub proof fn lemma_confines(c: io::Config, smi_cmd: nat, s4bios_req: nat, config: Config)
    requires
        c.pm1a matches Some(b) ==> b.len >= 2,
        c.pm1b matches Some(b) ==> b.len >= 2,
        smi_cmd != 0 ==> (c.smi matches Some(s) && s.port as nat == smi_cmd && s.s4bios as nat
            == s4bios_req),
    ensures
        intercepts::confines(intercepts(c, true, smi_cmd, s4bios_req, config), Backend::Vmx),
{
    reveal(intercepts::confines);
    let i = intercepts(c, true, smi_cmd, s4bios_req, config);
    assert forall|msr: nat| #[trigger] intercepts::sealed(msr) implies i.msr(
        msr,
        true,
    ) is Contained by {
        lemma_sealed(msr, config);
    }
    assert forall|msr: nat| #[trigger] intercepts::mtrr(msr) implies i.msr(msr, true) is Contained
        || i.msr(msr, true) is Shadowed by {
        lemma_ranges(TABLE@, config, msr as u32, true);
        msr::proofs::lemma_virtualized(msr as u32, true);
    }
    assert forall|msr: nat| #[trigger] intercepts::pinned(msr) != 0 implies intercepts::pins(
        i.msr(msr, true),
        intercepts::pinned(msr),
    ) by {
        lemma_pinned(msr, config);
    }
    msr::proofs::lemma_virtualized(0, true);
    lemma_ranges(TABLE@, config, 0x830, true);
    lemma_ranges(TABLE@, config, 0x1d9, true);
    lemma_ranges(TABLE@, config, 0xda0, true);
    assert(!msr::DEBUGCTL_ALLOWED & intercepts::DEBUGCTL_BTS == intercepts::DEBUGCTL_BTS)
        by (compute);
    assert(!(cpuid::XSS_VISIBLE as u64) & intercepts::XSS_PT == intercepts::XSS_PT) by (compute);
    assert(cr::CR4_OWNED & intercepts::CR4_CONFINED == intercepts::CR4_CONFINED) by (compute);
    assert(cr::CR0_NW & intercepts::CR0_CONFINED == intercepts::CR0_CONFINED) by (compute);
}

/// The ports that hv-spec's `policed` names exit: the PM1 control registers' ports, and the SMI
/// command port.
pub proof fn lemma_policed(
    c: io::Config,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    config: Config,
    port: u16,
)
    requires
        intercepts::policed(intercepts(c, pm1_only, smi_cmd, s4bios_req, config), port as nat),
    ensures
        io::spec::exits(port, c),
{
    let i = intercepts(c, pm1_only, smi_cmd, s4bios_req, config);
    let a = pm1(c.pm1a, s5(c).0);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && i.pm1[k].port <= port < i.pm1[k].port + i.pm1[k].len;
        if k < a.len() {
            assert(i.pm1[k] == a[k]);
        } else {
            assert(i.pm1[k] == pm1(c.pm1b, s5(c).1)[k - a.len()]);
        }
    }
}

/// hv never forwards a write that hv-spec's `refused` says it must not: a sleep request other than
/// S5, or the S4BIOS request at the SMI command port. It drops the write, or raises #GP if the
/// access wraps past port FFFFh.
pub proof fn lemma_refused(
    c: io::Config,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    config: Config,
    port: u16,
    size: u32,
    value: u32,
)
    requires
        size == 1 || size == 2 || size == 4,
        intercepts::refused(
            intercepts(c, pm1_only, smi_cmd, s4bios_req, config),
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
    let i = intercepts(c, pm1_only, smi_cmd, s4bios_req, config);
    let a = pm1(c.pm1a, s5(c).0);
    assert(io::SLP_EN == 0x20 && io::SLP_TYP_SHIFT == 2) by (compute);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && intercepts::sleeps(i.pm1[k], port as nat, size as nat, value) {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && intercepts::sleeps(i.pm1[k], port as nat, size as nat, value);
        if k < a.len() {
            assert(i.pm1[k] == a[k]);
            assert(io::spec::refused(c.pm1a, s5(c).0, port as int, size as int, value));
        } else {
            assert(i.pm1[k] == pm1(c.pm1b, s5(c).1)[k - a.len()]);
            assert(io::spec::refused(c.pm1b, s5(c).1, port as int, size as int, value));
        }
    } else {
        assert(io::spec::s4bios(c.smi, port as int, size as int, value));
    }
}

/// String I/O that touches a port that hv-spec's `policed` names, `at`, raises #GP: hv never
/// forwards it.
pub proof fn lemma_string(
    c: io::Config,
    pm1_only: bool,
    smi_cmd: nat,
    s4bios_req: nat,
    config: Config,
    port: u16,
    size: u32,
    write: Option<u32>,
    at: nat,
)
    requires
        size == 1 || size == 2 || size == 4,
        port <= at < port + size,
        intercepts::policed(intercepts(c, pm1_only, smi_cmd, s4bios_req, config), at),
    ensures
        io::spec::handle(port, size, write, true, c) == io::Outcome::Gp,
{
    let i = intercepts(c, pm1_only, smi_cmd, s4bios_req, config);
    let a = pm1(c.pm1a, s5(c).0);
    if exists|k: int|
        #![trigger i.pm1[k]]
        0 <= k < i.pm1.len() && i.pm1[k].port <= at < i.pm1[k].port + i.pm1[k].len {
        let k = choose|k: int|
            #![trigger i.pm1[k]]
            0 <= k < i.pm1.len() && i.pm1[k].port <= at < i.pm1[k].port + i.pm1[k].len;
        if k < a.len() {
            assert(i.pm1[k] == a[k]);
        } else {
            assert(i.pm1[k] == pm1(c.pm1b, s5(c).1)[k - a.len()]);
        }
    }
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
    }
}

} // verus!
