// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The steps of the hardware's own and hv's without the token (`State::environment`): each keeps
//! a safe state safe, and keeps what `State::env_keeps` names (`lemma_env_step`), which is
//! reflexive and transitive, so a trace of them does too (`lemma_env_trace`).

use vstd::prelude::*;

use super::super::super::*;
use super::super::nested::{lemma_svm_tlb_evicts_ok, lemma_svm_tlb_fill_ok, svm_tlb_ok};
use super::super::walks::{lemma_tlb_evicts_ok, lemma_tlb_fill_ok, tlb_ok};
use super::super::*;
use super::state::*;

verus! {

/// Whether the `i`th step of `trace` is one of the environment's.
pub open spec fn env_step_at(trace: Seq<State>, i: int) -> bool {
    trace[i].environment(trace[i + 1])
}

/// A trace of the environment's steps from a safe state keeps it safe, and keeps what
/// `State::env_keeps` names.
pub proof fn lemma_env_trace(trace: Seq<State>, k: int)
    requires
        0 <= k < trace.len(),
        trace[0].safe(),
        forall|i: int| 0 <= i < trace.len() - 1 ==> #[trigger] env_step_at(trace, i),
    ensures
        trace[k].safe(),
        trace[0].env_keeps(trace[k]),
    decreases k,
{
    if k == 0 {
        lemma_env_keeps_refl(trace[0]);
    } else {
        lemma_env_trace(trace, k - 1);
        assert(env_step_at(trace, k - 1));
        lemma_env_step(trace[k - 1], trace[k]);
        lemma_env_keeps_trans(trace[0], trace[k - 1], trace[k]);
    }
}

/// `State::env_keeps` is reflexive.
proof fn lemma_env_keeps_refl(s: State)
    ensures
        s.env_keeps(s),
{
}

/// `State::env_keeps` is transitive.
proof fn lemma_env_keeps_trans(s: State, t: State, u: State)
    requires
        s.env_keeps(t),
        t.env_keeps(u),
    ensures
        s.env_keeps(u),
{
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.cpu_keeps(u, c) by {
        assert(t.cpus.contains_key(c));
        assert(s.cpu_keeps(t, c));
        assert(t.cpu_keeps(u, c));
        let p = s.cpus[c];
        if !(p.activity is Firmware) && p.current_vmcs() is Some && runs_guest(p) {
            let v = p.current_vmcs()->Some_0;
            assert forall|e: u32| #[trigger] exit_keeps(e) implies (u.vmcss[v].fields)(e) == (
            s.vmcss[v].fields)(e) by {
                assert((t.vmcss[v].fields)(e) == (s.vmcss[v].fields)(e));
            }
        }
    }
}

/// One of the environment's steps keeps a safe state safe, and keeps what `State::env_keeps`
/// names.
proof fn lemma_env_step(s: State, t: State)
    requires
        s.safe(),
        s.environment(t),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    if s.background(t) {
        lemma_background(s, t);
    } else if s.hv_step(t) {
        lemma_hv_step(s, t);
    } else if exists|c: CpuId| #[trigger] s.cpus.contains_key(c) && s.vmx_exit(t, c) {
        let c = choose|c: CpuId| #[trigger] s.cpus.contains_key(c) && s.vmx_exit(t, c);
        lemma_vmx_exit(s, t, c);
    } else if exists|c: CpuId| #[trigger] s.cpus.contains_key(c) && s.svm_exit(t, c) {
        let c = choose|c: CpuId| #[trigger] s.cpus.contains_key(c) && s.svm_exit(t, c);
        lemma_svm_exit(s, t, c);
    } else if exists|c: CpuId, msr: u32, value: u64| #[trigger]
        s.guest_msr_write(t, c, msr, value) {
        let w = choose|c: CpuId, msr: u32, value: u64| #[trigger]
            s.guest_msr_write(t, c, msr, value);
        lemma_guest_msr_write(s, t, w.0, w.1, w.2);
    } else {
        let c = choose|c: CpuId| #[trigger] s.cpus.contains_key(c) && s.ap_start(t, c);
        lemma_ap_start(s, t, c);
    }
}

/// The hardware's own changes to memory and to what the processors cache keep a safe state safe:
/// no guest writes the frames of the tables or the filters, and what a processor caches comes from
/// the tables of the guest that it runs.
proof fn lemma_background(s: State, t: State)
    requires
        s.safe(),
        s.background(t),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    let u = State { mem: s.mem, ..t };
    assert forall|c: CpuId| #![trigger u.cpu_ok(c)] u.cpus.contains_key(c) implies u.cpu_ok(c)
        && current_ok(u, c) by {
        lemma_caches_ok(s, u, c);
    }
    lemma_cpus_step(s, u);
    lemma_aux(s);
    lemma_tables_kept(s, t, |a: PhysAddr| false);
    lemma_mem_transfer(u, t);
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.cpu_keeps(t, c) by {
        assert(s.caches(c, t.cpus[c]));
    }
}

/// What processor `c` caches after it evicts mappings, or caches more from the tables of the
/// guest that it runs, stays as `State::aux` wants it: a processor leases one root at most, so an
/// EPT that it leases is its guest's, and the ASIDs that it's committed to with other nested roots
/// than its guest's are other ASIDs.
proof fn lemma_caches_ok(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(c),
        t == (State { cpus: t.cpus, ..s }),
        s.caches(c, t.cpus[c]),
    ensures
        t.cpu_ok(c),
        current_ok(t, c),
{
    lemma_aux(s);
    assert(s.cpu_ok(c));
    let p = s.cpus[c];
    let q = t.cpus[c];
    let tables = s.labels.tables;
    assert forall|eptp: u64| #[trigger]
        t.labels.leased.contains((Root::Ept(eptp), c)) implies tlb_ok(
        t.mem,
        t.ept_caps,
        t.labels.tables,
        t.labels.lands(Root::Ept(eptp)),
        q.tlb,
        eptp,
    ) by {
        let lands = s.labels.lands(Root::Ept(eptp));
        if tlb_evicts(p.tlb, q.tlb) {
            lemma_tlb_evicts_ok(s.mem, s.ept_caps, tables, lands, p.tlb, q.tlb, eptp);
        } else {
            let controls = s.vmcss[p.current_vmcs()->Some_0].controls();
            assert(s.labels.leased.contains((Root::Ept(controls.eptp), c)));
            assert(Root::Ept(eptp) == Root::Ept(controls.eptp));
            lemma_leased_root(s, Root::Ept(controls.eptp), c);
            lemma_tlb_fill_ok(
                s.mem,
                s.ept_caps,
                tables,
                lands,
                vmx_context(controls),
                p.tlb,
                q.tlb,
                eptp,
            );
        }
    }
    if svm_tlb_evicts(p.svm_tlb, q.svm_tlb) {
        if let Activity::SvmGuest { entered: true, controls, .. } = p.activity {
            lemma_svm_tlb_evicts_ok(
                s.mem,
                s.npt_caps,
                tables,
                s.labels.lands(Root::Npt(controls.ncr3)),
                p.svm_tlb,
                q.svm_tlb,
                controls.asid,
            );
        }
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((c, asid, ncr3)) implies t.asid_ok(c, asid, ncr3) by {
            lemma_svm_tlb_evicts_ok(
                s.mem,
                s.npt_caps,
                tables,
                s.labels.lands(Root::Npt(ncr3)),
                p.svm_tlb,
                q.svm_tlb,
                asid,
            );
        }
    } else if let Activity::SvmGuest { controls, .. } = p.activity {
        let ctx = svm_context(controls);
        let lands_ctx = s.labels.lands(Root::Npt(controls.ncr3));
        lemma_leased_root(s, Root::Npt(controls.ncr3), c);
        lemma_svm_tlb_fill_ok(
            s.mem,
            s.npt_caps,
            tables,
            lands_ctx,
            lands_ctx,
            ctx,
            p.svm_tlb,
            q.svm_tlb,
            controls.asid,
        );
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((c, asid, ncr3)) implies t.asid_ok(c, asid, ncr3) by {
            assert(s.asid_ok(c, asid, ncr3));
            if asid == controls.asid {
                assert(ncr3 == controls.ncr3);
            }
            lemma_svm_tlb_fill_ok(
                s.mem,
                s.npt_caps,
                tables,
                lands_ctx,
                s.labels.lands(Root::Npt(ncr3)),
                ctx,
                p.svm_tlb,
                q.svm_tlb,
                asid,
            );
        }
    }
}

/// hv's steps without the token keep a safe state safe, and keep what `State::env_keeps` names:
/// its writes to its registers and MSRs and the IPIs that it sends by proof
/// (`lemma_hv_reg_step`), and its stores and its changes to its labels as `State::hv_store_step`
/// takes it.
proof fn lemma_hv_step(s: State, t: State)
    requires
        s.safe(),
        s.hv_step(t),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    if s.hv_reg_step(t) {
        lemma_hv_reg_step(s, t);
    } else {
        assert(t.cpus == s.cpus && t.vmcss == s.vmcss);
    }
}

/// hv's writes to its registers and MSRs, and the IPIs that it sends, keep a safe state safe, and
/// keep what `State::env_keeps` names: a processor that receives an IPI from hv stays out of the
/// firmware, and in the same VMX operation, as `State::guest_ok` keeps those that wait for a
/// start-up IPI, or run the AP trampoline, outside it, and caches nothing if INIT resets it; any
/// other keeps what `State::safe` reads of it.
pub proof fn lemma_hv_reg_step(s: State, t: State)
    requires
        s.safe(),
        s.hv_reg_step(t),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    assert forall|d: CpuId| #![trigger t.cpu_ok(d)] t.cpus.contains_key(d) implies t.cpu_ok(d)
        && current_ok(t, d) by {
        lemma_hv_keeps_ok(s, t, d);
    }
    lemma_cpus_step(s, t);
    assert forall|d: CpuId| #[trigger] s.cpus.contains_key(d) implies s.cpu_keeps(t, d) by {
        lemma_hv_keeps_ok(s, t, d);
    }
}

/// A processor that a step of hv's without the token changes as `State::hv_keeps` says, and only
/// that, ends as `State::aux` and `State::currents_ok` want it, and keeps what `State::env_keeps`
/// names.
proof fn lemma_hv_keeps_ok(s: State, t: State, d: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(d),
        t == (State { cpus: t.cpus, ..s }),
        State::hv_keeps(s.cpus[d], t.cpus[d]),
    ensures
        t.cpu_ok(d),
        current_ok(t, d),
        s.cpu_keeps(t, d),
{
    lemma_aux(s);
    assert(s.cpu_ok(d));
    if exists|icr: u64| #[trigger] receives(s.cpus[d], t.cpus[d], icr) {
        let icr = choose|icr: u64| #[trigger] receives(s.cpus[d], t.cpus[d], icr);
        lemma_receives_ok(s, t, d, icr);
    }
}

/// What processor `d` keeps when it receives an IPI: it stays out of the firmware, and in the same
/// VMX operation, and doesn't start a guest.
proof fn lemma_receives_keeps(s: State, t: State, d: CpuId, icr: u64)
    requires
        s.guest_ok(d),
        t.vmcss == s.vmcss,
        receives(s.cpus[d], t.cpus[d], icr),
    ensures
        s.cpu_keeps(t, d),
{
}

/// A processor that receives an IPI ends as `State::aux` and `State::currents_ok` want it, and
/// keeps what `State::env_keeps` names.
proof fn lemma_receives_ok(s: State, t: State, d: CpuId, icr: u64)
    requires
        s.safe(),
        s.cpus.contains_key(d),
        t == (State { cpus: t.cpus, ..s }),
        receives(s.cpus[d], t.cpus[d], icr) || t.cpus[d] == s.cpus[d],
    ensures
        t.cpu_ok(d),
        current_ok(t, d),
        s.cpu_keeps(t, d),
{
    lemma_aux(s);
    assert(s.cpu_ok(d));
    if t.cpus[d] != s.cpus[d] {
        lemma_receives_keeps(s, t, d, icr);
        lemma_no_mappings_ok(s.mem, s.ept_caps, s.npt_caps, s.labels.tables);
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((d, asid, ncr3)) implies t.asid_ok(d, asid, ncr3) by {
            if !initialized(t.cpus[d]) {
                assert(s.asid_ok(d, asid, ncr3));
            }
        }
    }
}

/// A VM exit keeps a safe state safe, and keeps what `State::env_keeps` names.
proof fn lemma_vmx_exit(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(c),
        s.vmx_exit(t, c),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    let v = s.cpus[c].current_vmcs()->Some_0;
    let u = State { mem: s.mem, ..t };
    assert(s.vmcss[v].active == Some(c));
    lemma_cached_evicts(s, u, c);
    lemma_one_cpu(s, u, c);
    lemma_aux(s);
    lemma_tables_kept(s, t, |a: PhysAddr| false);
    lemma_mem_transfer(u, t);
    assert(t.vmcss.dom() =~= s.vmcss.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert forall|d: CpuId| #[trigger] s.cpus.contains_key(d) implies s.cpu_keeps(t, d) by {
        if d != c {
            if let Some(w) = s.cpus[d].current_vmcs() {
                if !(s.cpus[d].activity is Firmware) {
                    assert(s.vmcss[w].active == Some(d));
                }
            }
        }
    }
}

/// A #VMEXIT keeps a safe state safe, and keeps what `State::env_keeps` names: it writes only the
/// guest's VMCB, which holds no frame of the tables or the filters.
proof fn lemma_svm_exit(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(c),
        s.svm_exit(t, c),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    let vmcb = s.cpus[c].svm_vmcb()->Some_0;
    let u = State { mem: s.mem, ..t };
    lemma_aux(s);
    assert(s.cpu_ok(c));
    lemma_cached_evicts(s, u, c);
    lemma_one_cpu(s, u, c);
    lemma_tables_kept(s, t, |a: PhysAddr| vmcb <= a < vmcb + PAGE);
    lemma_mem_transfer(u, t);
    assert(t.cpus.dom() =~= s.cpus.dom());
}

/// A guest's WRMSR that doesn't exit keeps a safe state safe, and keeps what `State::env_keeps`
/// names. Its write of the x2APIC ICR exits (T5).
proof fn lemma_guest_msr_write(s: State, t: State, c: CpuId, msr: u32, value: u64)
    requires
        s.safe(),
        s.guest_msr_write(t, c, msr, value),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    let p = s.cpus[c];
    if msr == MSR_X2APIC_ICR {
        assert(s.interrupts_ok(c));
    } else if msr == MSR_PAT && p.svm_nested() {
        lemma_env_keeps_refl(s);
    } else {
        let q = msr_written(p, msr, value);
        assert(q.activity == p.activity && q.vmx == p.vmx && q.tlb == p.tlb && q.svm_tlb
            == p.svm_tlb);
        lemma_aux(s);
        assert(s.cpu_ok(c));
        lemma_cached_evicts(s, t, c);
        lemma_one_cpu(s, t, c);
        assert(t.cpus.dom() =~= s.cpus.dom());
    }
}

/// The AP trampoline's reaching hv keeps a safe state safe, and keeps what `State::env_keeps`
/// names.
proof fn lemma_ap_start(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(c),
        s.ap_start(t, c),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    lemma_aux(s);
    assert(s.cpu_ok(c));
    lemma_cached_evicts(s, t, c);
    lemma_one_cpu(s, t, c);
    assert(t.cpus.dom() =~= s.cpus.dom());
}

} // verus!
