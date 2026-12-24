// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_hwspec::vmx::exit_info::{ept_violation, io_access};
use hv_spec::abi::field;
use hv_spec::exit as model;
use hv_spec::exit::ExitInfo as ModelInfo;
use hv_spec::hypercall::child_code;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;

use crate::guest::spec::Guest;
use crate::nested::spec::perms;

use super::spec::*;
use super::*;

verus! {

/// hv's routing agrees with hv-spec's exits (`agrees`), whatever the hardware reported about the
/// exit (`info`), given the facts that the refinement provides: the policy and the vLAPIC
/// decide `covered` (`model::covers`); a child's nested fault is an access its space doesn't allow,
/// or one at an address that the processor refuses (`reserved`);
/// hv refuses a child's VMCALL itself (`refused`) exactly when it keeps the partition's hypercall
/// page and the TLFS refuses the call (`model::refused`); a child's VMCALL isn't in its
/// partition's hypercall policy while hv keeps the page (one that it lists is hv's to serve,
/// hv-spec's `Exit::FastCall`, which hv-vp's run handles apart, `child::fast`); and
/// `vlapic` is a child's partition's stage B flag (`apic`), with `halt` what hv decides at a
/// stage B child's HLT, which is hv-spec's decision for the VP that the HLT leaves
/// (`halt_decision` of `hlt_vp`), and None elsewhere. The root has no vLAPIC (`inv_root`), and a
/// stage B access carries the result that the VP's vLAPIC allows. A child's access to the hypercall
/// page's MSRs that its policy covers is hv's (`served`), whether or not hv keeps the page, and so
/// is its access to the VP index's or reference time's MSRs, at any host TSC `tsc`, and the root's
/// intercepts carry whatever the CPU answered (`observed`).
pub proof fn lemma_route(
    s: State,
    cpu: CpuId,
    e: Exit,
    g: Guest,
    covered: bool,
    vmm_window: bool,
    vlapic: bool,
    insn: Seq<u8>,
    refused: bool,
    halt: Option<model::Halt>,
    result: model::ApicResult,
    tsc: nat,
    observed: model::Observed,
    info: ModelInfo,
)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[ROOT].apic,
        e matches Exit::Msr { msr, .. } ==> covered == model::covers(
            s.partitions[s.running(cpu).partition],
            msr as nat,
        ),
        e matches Exit::NestedFault { gpa, access, reserved, .. } ==> s.running(cpu).partition
            == ROOT || reserved || !(s.aspace(s.running(cpu).partition).contains_key(
            (gpa / 4096) as nat,
        ) && perms(access).within(s.aspace(s.running(cpu).partition)[(gpa / 4096) as nat].perms)),
        e is Hypercall && s.running(cpu).partition != ROOT ==> {
            let part = s.partitions[s.running(cpu).partition];
            let regs = s.vp(s.running(cpu)).regs;
            &&& refused == (model::keeps_page(part) && model::refused(regs, part.hypercall_page))
            &&& model::keeps_page(part) ==> !part.hypercall_policy.contains(child_code(regs))
        },
        s.running(cpu).partition != ROOT ==> vlapic == s.partitions[s.running(cpu).partition].apic,
        s.running(cpu).partition != ROOT && vlapic ==> (apic_access(e) matches Some(op)
            ==> model::vp_apic_allows(s.vp(s.running(cpu)), op, result, info, tsc)),
        e is Hlt && s.running(cpu).partition != ROOT && vlapic ==> halt == Some(
            model::halt_decision(model::hlt_vp(s, cpu, info)),
        ),
        !(e is Hlt && s.running(cpu).partition != ROOT && vlapic) ==> halt is None,
    ensures
        ({
            let root = s.running(cpu).partition == ROOT;
            agrees(
                s,
                cpu,
                route(e, root, covered, vmm_window, refused, vlapic),
                model_exit(
                    e,
                    g,
                    root,
                    covered,
                    vmm_window,
                    vlapic,
                    insn,
                    refused,
                    halt,
                    result,
                    tsc,
                    observed,
                ),
                info,
            )
        }),
{
}

/// hv's return of a child's CPU to the root right after it handled an exit is hv-spec's
/// `Exit::Yield` step, from the state that handling the exit left (`after_handled`), whatever exit
/// that was, but a stage B HLT or an EOI broadcast that ended the run itself, after which there's no
/// run to yield. So it covers both of the owner's rules against exception-delivery loops: the
/// return after an exception that interrupted a delivery (`reflect::reflection`'s `to_root`), and
/// the return after `HANDLED_LIMIT` handled exits.
pub proof fn lemma_yield(s: State, cpu: CpuId, x: Option<model::Exit>, info: ModelInfo)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        x matches Some(model::Exit::StageBHlt { decision }) ==> decision is Wake,
        x matches Some(model::Exit::Apic { result, .. }) ==> !model::eoi_broadcast(result),
    ensures
        model::exit(
            after_handled(s, cpu, x, info),
            yielded(s, cpu, x, info),
            cpu,
            model::Exit::Yield,
            info,
        ),
{
}

/// A `reportable` exit's own report of it (`ExitInfo::report`) reports it (`ExitInfo::reports`):
/// hv-spec decodes its IDT-vectoring information as the delivery that the exit cut short
/// (`event::proofs::lemma_vectored`, `event::proofs::lemma_encoded`), with the exit's instruction
/// length, which is a software event's own as far as its pending interruption holds it. It
/// describes a well-formed exit (Exit::described), one whose control register, if any, a
/// qualification names (lemma_encoded).
pub proof fn lemma_report(info: ExitInfo)
    requires
        info.reportable(),
    ensures
        info.reports(info.report()),
        info.exit.wf() && (info.exit matches Exit::CrAccess { cr, .. } ==> cr < 16)
            ==> info.exit.described(info.report()),
{
    use crate::event::spec::{encoded, interruption};
    let (m, len) = (info.report(), info.insn_len);
    let (vectoring, code) = encoded(info.interrupted);
    if info.exit.wf() && (info.exit matches Exit::CrAccess { cr, .. } ==> cr < 16) {
        lemma_encoded(
            info.exit,
            model::ExitInfo {
                reason: 0,
                qualification: 0,
                instruction_length: len as nat,
                instruction_info: 0,
                interruption_info: 0,
                interruption_error_code: 0,
                idt_vectoring_info: vectoring as nat,
                idt_vectoring_error_code: code as nat,
                guest_physical_address: 0,
                guest_linear_address: 0,
            },
        );
    }
    crate::event::proofs::lemma_vectored(m, vectoring, code, len);
    crate::event::proofs::lemma_encoded(info.interrupted, len);
    if let Some(Injection::Software { insn_len, .. }) = info.interrupted {
        assert(len & 0xf == insn_len & 0xf) by (bit_vector)
            requires
                len == insn_len & 0xf,
        ;
    }
    assert(model::cut_short(m) == interruption(info.interrupted) as int);
}

/// Exit `e`'s fields in VMX's form (`Exit::encoded`) describe it (`Exit::described`), where `e` is
/// well formed and its control register, if any, is one of the 16 that a qualification names, and
/// leave the rest of report `r`, so the delivery that it says that the exit cut short too
/// (`model::cut_short`).
pub proof fn lemma_encoded(e: Exit, r: model::ExitInfo)
    requires
        e.wf(),
        e matches Exit::CrAccess { cr, .. } ==> cr < 16,
    ensures
        e.described(e.encoded(r)),
        e.encoded(r).instruction_length == r.instruction_length,
        e.encoded(r).idt_vectoring_info == r.idt_vectoring_info,
        e.encoded(r).idt_vectoring_error_code == r.idt_vectoring_error_code,
        model::cut_short(e.encoded(r)) == model::cut_short(r),
{
    use hv_hwspec::bits::mask;
    use hv_hwspec::vmx::exit_info::{EXIT_VMCLEAR, EXIT_VMXON};
    use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_small_mod};
    use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest};

    lemma2_to64();
    lemma2_to64_rest();
    let m = e.encoded(r);
    match e {
        Exit::Nmi | Exit::MachineCheck { .. } => {
            assert(field(0x8000_0202, 31, 2) == 1 && field(0x8000_0202, 8, 8) == 2 && field(
                0x8000_0312,
                31,
                2,
            ) == 1 && field(0x8000_0312, 8, 8) == 3 && field(0x8000_0312, 0, 0x100) == 18)
                by (compute);
        },
        Exit::VirtInstruction => assert(EXIT_VMCLEAR <= EXIT_VMXON) by (compute_only),
        Exit::PortIo { port, size, write, string, rep } => {
            let q = io_qualification(port, size, write, string, rep);
            let (s, i, t, p) = (
                (size - 1) as u64,
                flag(!write, 0x8),
                flag(string, 0x10),
                port as u64,
            );
            let x = flag(rep, 0x20);
            assert(q & 7 == s && (q & 8 != 0) == (i == 8) && (q & 0x10 != 0) == (t == 0x10) && (q
                & 0x20 != 0) == (x == 0x20) && (q >> 16u64) & 0xffff == p) by (bit_vector)
                requires
                    q == s | i | t | x | (p << 16u64),
                    s < 8 && p < 0x1_0000,
                    i == 0 || i == 8,
                    t == 0 || t == 0x10,
                    x == 0 || x == 0x20,
            ;
            lemma_io_access(q);
            lemma_whole(q);
        },
        Exit::NestedFault { access, linear, final_translation, .. } => {
            let valid = linear is Some || final_translation;
            let q = fault_qualification(access, valid, final_translation);
            let (a, b, c) = (flag(access.read, 1), flag(access.write, 2), flag(access.execute, 4));
            let (d, f) = (flag(valid, 0x80), flag(final_translation, 0x100));
            assert((q & 1 != 0) == (a == 1) && (q & 2 != 0) == (b == 2) && (q & 4 != 0) == (c == 4)
                && (q & 0x80 != 0) == (d == 0x80) && (q & 0x180 == 0x180) == (d == 0x80 && f
                == 0x100)) by (bit_vector)
                requires
                    q == a | b | c | d | f,
                    a == 0 || a == 1,
                    b == 0 || b == 2,
                    c == 0 || c == 4,
                    d == 0 || d == 0x80,
                    f == 0 || f == 0x100,
            ;
            lemma_ept_violation(q);
            lemma_whole(q);
        },
        Exit::CrAccess { cr, op } => {
            let (q, c) = (qualification(cr, op), cr as u64);
            let (k, g) = match op {
                CrOp::Write { gpr } => (0u64, gpr as u64),
                CrOp::Read { gpr } => (1u64, gpr as u64),
                CrOp::Clts => (2u64, 0u64),
                CrOp::Lmsw { .. } => (3u64, 0u64),
            };
            assert(mask(3, 0) == 0xf && mask(5, 4) == 0x30 && mask(11, 8) == 0xf00) by (compute);
            assert((q & 0xf) >> 0u64 == c && (q & 0x30) >> 4u64 == k && (q & 0xf00) >> 8u64 == g)
                by (bit_vector)
                requires
                    q == c | (k << 4u64) | (g << 8u64),
                    c < 16 && k < 4 && g < 16,
            ;
            lemma_whole(q);
        },
        Exit::Exception { vector, error_code, payload, software } => {
            let t: int = if software {
                6
            } else {
                3
            };
            let b: int = if error_code is Some {
                1
            } else {
                0
            };
            let i = m.interruption_info as int;
            lemma_fundamental_div_mod_converse(i, 0x100, 0x80_0000 + 8 * b + t, vector as int);
            lemma_fundamental_div_mod_converse(0x80_0000 + 8 * b + t, 8, 0x10_0000 + b, t);
            lemma_fundamental_div_mod_converse(i, 0x800, 0x10_0000 + b, vector as int + 0x100 * t);
            lemma_fundamental_div_mod_converse(0x10_0000 + b, 2, 0x8_0000, b);
            lemma_fundamental_div_mod_converse(
                i,
                0x8000_0000,
                1,
                vector as int + 0x100 * t + 0x800 * b,
            );
            assert(m.interruption_info / 1 == m.interruption_info) by (nonlinear_arith);
            assert(m.qualification / 1 == m.qualification) by (nonlinear_arith);
            assert(m.interruption_error_code / 1 == m.interruption_error_code) by (nonlinear_arith);
            lemma_small_mod(payload as nat, pow2(64));
            if let Some(code) = error_code {
                lemma_small_mod(code as nat, 0x1_0000_0000);
            }
            assert(payload & !0x1_e80fu64 == 0 ==> payload & 0x1_e80fu64 == payload)
                by (bit_vector);
        },
        _ => {},
    }
}

/// A 64-bit field `q` read as a whole (`abi::field`) is `q`.
pub proof fn lemma_whole(q: u64)
    ensures
        field(q as nat, 0, pow2(64)) == q as nat,
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    assert((q as nat) / 1 == q as nat) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_small_mod(q as nat, pow2(64));
}

/// Qualification `q`'s port I/O fields (hv-hwspec's `vmx::exit_info::io_access`) are its bits 2:0
/// (the size less 1), 3, 4, 5, and 31:16 (Table 30-5).
pub proof fn lemma_io_access(q: u64)
    ensures
        io_access(q).size == (q & 7) + 1,
        io_access(q).input == (q & 8 != 0),
        io_access(q).string == (q & 0x10 != 0),
        io_access(q).rep == (q & 0x20 != 0),
        io_access(q).port == ((q >> 16u64) & 0xffff) as u16,
{
    assert(hv_hwspec::bits::mask(2, 0) == 7 && hv_hwspec::bits::mask(31, 16) == 0xffff_0000)
        by (compute);
    assert((q & 7) >> 0u64 == q & 7 && q & 7 < 8 && (q & 0xffff_0000) >> 16u64 == (q >> 16u64)
        & 0xffff && (q & (1u64 << 3u64) != 0) == (q & 8 != 0) && (q & (1u64 << 4u64) != 0) == (q
        & 0x10 != 0) && (q & (1u64 << 5u64) != 0) == (q & 0x20 != 0)) by (bit_vector);
}

/// Qualification `q`'s nested fault fields (hv-hwspec's `vmx::exit_info::ept_violation`) are its
/// bits 0, 1, 2, and 7, and bits 7 and 8 together (Table 30-7).
pub proof fn lemma_ept_violation(q: u64)
    ensures
        ept_violation(q).read == (q & 1 != 0),
        ept_violation(q).write == (q & 2 != 0),
        ept_violation(q).fetch == (q & 4 != 0),
        ept_violation(q).linear_valid == (q & 0x80 != 0),
        ept_violation(q).linear_translation == (q & 0x180 == 0x180),
{
    assert((q & (1u64 << 0u64) != 0) == (q & 1 != 0) && (q & (1u64 << 1u64) != 0) == (q & 2 != 0)
        && (q & (1u64 << 2u64) != 0) == (q & 4 != 0) && (q & (1u64 << 7u64) != 0) == (q & 0x80 != 0)
        && ((q & (1u64 << 7u64) != 0 && q & (1u64 << 8u64) != 0) == (q & 0x180 == 0x180)))
        by (bit_vector);
}

} // verus!
