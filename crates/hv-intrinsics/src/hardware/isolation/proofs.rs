// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that `State::safe` holds when hv starts, and that the hardware's steps, hv's steps
//! without the token, and each VM instruction keep it, given what `machine` holds of the
//! hardware.

use vstd::prelude::*;

pub use self::env::lemma_hv_reg_step;
use self::env::{env_step_at, lemma_env_trace};
use self::state::*;
use super::super::*;
use super::nested::{lemma_svm_tlb_empty_ok, lemma_svm_tlb_evicts_ok};
use super::*;

mod env;
mod state;

verus! {

/// hv starts in a safe state.
pub proof fn lemma_booted_safe(s: State, bsp: CpuId, tables: PhysAddr, size: nat)
    requires
        s.booted(bsp, tables, size),
    ensures
        s.safe(),
{
    assert forall|c: CpuId| #![trigger s.cpu_ok(c)] s.cpus.contains_key(c) implies s.cpu_ok(c) by {
        lemma_no_mappings_ok(s.mem, s.ept_caps, s.npt_caps, s.labels.tables);
    }
    lemma_aux_intro(s);
}

/// Steps of the hardware's own and hv's without the token keep a safe state safe, and keep what
/// `env_keeps` names.
pub proof fn lemma_env_steps(s: State, t: State)
    requires
        s.safe(),
        s.environment_steps(t),
    ensures
        t.safe(),
        s.env_keeps(t),
{
    let trace = choose|trace: Seq<State>| #[trigger]
        trace.len() > 0 && trace[0] == s && trace.last() == t && forall|i: int|
            #![trigger trace[i]]
            0 <= i < trace.len() - 1 ==> trace[i].environment(trace[i + 1]);
    assert forall|i: int| 0 <= i < trace.len() - 1 implies #[trigger] env_step_at(trace, i) by {
        assert(trace[i].environment(trace[i + 1]));
    }
    lemma_env_trace(trace, trace.len() - 1);
}

/// VMXON keeps a safe state safe.
pub proof fn lemma_vmxon(s: State, t: State, c: CpuId, region: PhysAddr, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmxon(t, c, region, r),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => lemma_host_step(s, t, c),
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// VMXOFF keeps a safe state safe.
pub proof fn lemma_vmxoff(s: State, t: State, c: CpuId, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmxoff(t, c, r),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => {
            let u = State { mem: s.mem, ..t };
            lemma_host_step(s, u, c);
            lemma_aux(s);
            lemma_tables_kept(s, t, |a: PhysAddr| false);
            lemma_mem_transfer(u, t);
        },
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// Whether the VMCS at `v` isn't active on a processor other than `c`.
pub open spec fn not_active_elsewhere(s: State, c: CpuId, v: PhysAddr) -> bool {
    s.vmcss.contains_key(v) && s.vmcss[v].active is Some ==> s.vmcss[v].active == Some(c)
}

/// VMCLEAR of a VMCS region that the hardware owns, and that isn't active on another processor,
/// keeps a safe state safe.
pub proof fn lemma_vmclear(s: State, t: State, c: CpuId, v: PhysAddr, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmclear(t, c, v, r),
        s.owns(v, Purpose::Vmcs, PAGE),
        not_active_elsewhere(s, c, v),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => {
            let u = State { mem: s.mem, ..t };
            lemma_host_step(s, u, c);
            lemma_aux(s);
            lemma_tables_kept(s, t, |a: PhysAddr| v <= a < v + PAGE);
            lemma_mem_transfer(u, t);
        },
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// VMPTRLD of a VMCS that isn't active on another processor keeps a safe state safe.
pub proof fn lemma_vmptrld(s: State, t: State, c: CpuId, v: PhysAddr, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmptrld(t, c, v, r),
        not_active_elsewhere(s, c, v),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => lemma_host_step(s, t, c),
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// VMREAD keeps a safe state safe.
pub proof fn lemma_vmread(s: State, t: State, c: CpuId, r: Result<u64, VmFail>)
    requires
        s.safe(),
        s.vmread(t, c, r),
    ensures
        t.safe(),
{
    if let Err(fail) = r {
        lemma_vm_failed(s, t, c, fail);
    }
}

/// VMWRITE keeps a safe state safe.
pub proof fn lemma_vmwrite(
    s: State,
    t: State,
    c: CpuId,
    field: u32,
    value: u64,
    r: Result<(), VmFail>,
)
    requires
        s.safe(),
        s.vmwrite(t, c, field, value, r),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => lemma_current_written(s, t, c),
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// INVEPT keeps a safe state safe.
pub proof fn lemma_invept(
    s: State,
    t: State,
    c: CpuId,
    kind: InveptType,
    eptp: u64,
    r: Result<(), VmFail>,
)
    requires
        s.safe(),
        s.invept(t, c, kind, eptp, r),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => lemma_host_step(s, t, c),
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// INVVPID keeps a safe state safe.
pub proof fn lemma_invvpid(
    s: State,
    t: State,
    c: CpuId,
    kind: InvvpidType,
    vpid: u16,
    addr: u64,
    r: Result<(), VmFail>,
)
    requires
        s.safe(),
        s.invvpid(t, c, kind, vpid, addr, r),
    ensures
        t.safe(),
{
    match r {
        Ok(()) => lemma_host_step(s, t, c),
        Err(fail) => lemma_vm_failed(s, t, c, fail),
    }
}

/// A VM entry keeps a safe state safe if the current VMCS's controls are within the model and
/// the processor leases their EPT's root.
pub proof fn lemma_vm_entry(s: State, t: State, c: CpuId, resume: bool, r: Result<VmxEntry, VmFail>)
    requires
        s.safe(),
        s.vm_entry(t, c, resume, r),
        s.cpus[c].current_vmcs() matches Some(v) ==> {
            let controls = s.vmcss[v].controls();
            &&& controls_modeled(controls)
            &&& s.labels.leased.contains((Root::Ept(controls.eptp), c))
        },
    ensures
        t.safe(),
{
    if let Some(v) = s.cpus[c].current_vmcs() {
        if r == Ok::<VmxEntry, VmFail>(VmxEntry::Exited) {
            let f = s.vmcss[v].fields;
            assert(controls_of(t.vmcss[v].fields) == controls_of(f));
            lemma_cached_evicts(s, t, c);
            lemma_one_cpu(s, t, c);
        } else {
            lemma_current_written(s, t, c);
        }
    }
}

/// A VMRUN keeps a safe state safe if the VMCB's controls turn on nested paging, with an ASID
/// other than 0 and a root that the processor leases, and a TLB control that flushes every ASID's
/// mappings, or an ASID that hv has committed the processor to (`Labels`), the VMCB is one of
/// hv's, and the hardware owns the processor's host save area.
pub proof fn lemma_svm_entry(
    s: State,
    t: State,
    c: CpuId,
    vmcb: PhysAddr,
    host: PhysAddr,
    r: SvmEntry,
)
    requires
        s.safe(),
        s.svm_entry(t, c, vmcb, host, r),
        svm_controls(s.mem, vmcb).nested,
        svm_controls(s.mem, vmcb).asid != 0,
        s.labels.leased.contains((Root::Npt(svm_controls(s.mem, vmcb).ncr3), c)),
        svm_controls(s.mem, vmcb).tlb_control == 1 || s.labels.committed.contains(
            (c, svm_controls(s.mem, vmcb).asid),
        ),
        s.labels.vmcbs.contains(vmcb),
        s.owns(s.cpus[c].hsave_pa, Purpose::HostSave, PAGE),
    ensures
        t.safe(),
{
    let p = s.cpus[c];
    match r {
        SvmEntry::Gated => lemma_host_step(s, t, c),
        SvmEntry::Exited => {
            let u = State { mem: s.mem, ..t };
            let q = u.cpus[c];
            let controls = svm_controls(s.mem, vmcb);
            lemma_aux(s);
            assert(s.cpu_ok(c));
            assert(svm_tlb_evicts(p.svm_tlb, q.svm_tlb));
            if q.activity matches Activity::SvmGuest { entered: true, .. } {
                assert(vmrun_takes(p, q, vmcb, host, controls, true));
                if controls.tlb_control == 1 {
                    lemma_svm_tlb_empty_ok(
                        s.mem,
                        s.npt_caps,
                        s.labels.tables,
                        q.svm_tlb,
                        controls.asid,
                    );
                } else {
                    lemma_svm_tlb_evicts_ok(
                        s.mem,
                        s.npt_caps,
                        s.labels.tables,
                        p.svm_tlb,
                        q.svm_tlb,
                        controls.asid,
                    );
                }
            }
            lemma_cached_evicts(s, u, c);
            lemma_one_cpu(s, u, c);
            lemma_tables_kept(
                s,
                t,
                |a: PhysAddr| p.hsave_pa <= a < p.hsave_pa + PAGE || vmcb <= a < vmcb + PAGE,
            );
            lemma_mem_transfer(u, t);
        },
    }
}

/// VMSAVE to one of hv's VMCBs (`Labels`), or to a region of a page or more that the hardware
/// owns, keeps a safe state safe.
pub proof fn lemma_vmsave(s: State, t: State, c: CpuId, vmcb: PhysAddr)
    requires
        s.safe(),
        s.vmsave(t, c, vmcb),
        s.labels.vmcbs.contains(vmcb) || (s.owned.contains_key(vmcb) && s.owned[vmcb].size >= PAGE),
    ensures
        t.safe(),
{
    lemma_aux(s);
    lemma_tables_kept(s, t, |a: PhysAddr| vmcb + VMCB_SAVE <= a < vmcb + PAGE);
    lemma_mem_transfer(s, t);
}

/// CLGI keeps a safe state safe.
pub proof fn lemma_clgi(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.clgi(t, c),
    ensures
        t.safe(),
{
    lemma_host_step(s, t, c);
}

/// Ending a processor's leases, but that of the root of the guest that it runs, keeps a safe
/// state safe.
pub proof fn lemma_release(s: State, c: CpuId)
    requires
        s.safe(),
    ensures
        s.released(c).safe(),
{
    let t = s.released(c);
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    assert forall|d: CpuId| #![trigger t.cpu_ok(d)] t.cpus.contains_key(d) implies t.cpu_ok(d) by {
        assert(s.cpu_ok(d));
    }
    lemma_aux_intro(t);
}

/// Giving the hardware a region that holds no frame of the tables keeps a safe state safe, though
/// the region's contents become unknown.
pub proof fn lemma_give(s: State, t: State, base: PhysAddr, region: Region)
    requires
        s.safe(),
        !s.owned.contains_key(base),
        forall|a: PhysAddr|
            base <= a < base + region.size ==> !s.labels.tables.contains(
                #[trigger] frame_number(a),
            ),
        t == (State { owned: s.owned.insert(base, region), mem: t.mem, ..s }),
        forall|a: PhysAddr| #[trigger] (t.mem)(a) != (s.mem)(a) ==> base <= a < base + region.size,
    ensures
        t.safe(),
{
    let u = State { owned: s.owned.insert(base, region), ..s };
    lemma_aux(s);
    lemma_t1_transfer(s, u);
    assert forall|b: PhysAddr, a: PhysAddr| #[trigger]
        u.owned.contains_key(b) && b <= a < b + u.owned[b].size implies !u.labels.tables.contains(
        #[trigger] frame_number(a),
    ) by {
        if b != base {
            assert(s.owned.contains_key(b));
        }
    }
    assert forall|d: CpuId| #![trigger u.cpu_ok(d)] u.cpus.contains_key(d) implies u.cpu_ok(d) by {
        assert(s.cpu_ok(d));
    }
    lemma_aux_intro(u);
    lemma_mem_transfer(u, t);
}

/// A failed VMX instruction keeps a safe state safe.
proof fn lemma_vm_failed(s: State, t: State, c: CpuId, fail: VmFail)
    requires
        s.safe(),
        s.vm_failed(t, c, fail),
    ensures
        t.safe(),
{
    if fail == VmFail::Valid {
        lemma_current_written(s, t, c);
    }
}

/// A step of hv's that writes only fields of the current VMCS keeps a safe state safe.
proof fn lemma_current_written(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.hosts(c),
        s.cpus[c].current_vmcs() matches Some(v) && t == s.with_vmcs(
            v,
            Vmcs { fields: t.vmcss[v].fields, ..s.vmcss[v] },
        ),
    ensures
        t.safe(),
{
    assert(s.cpus.insert(c, s.cpus[c]) =~= s.cpus);
    lemma_host_step(s, t, c);
}

/// Labeling a page that holds no frame of the tables as one of hv's VMCBs keeps a safe state
/// safe.
pub proof fn lemma_claim(s: State, vmcb: PhysAddr)
    requires
        s.safe(),
        forall|a: PhysAddr|
            vmcb <= a < vmcb + PAGE ==> !s.labels.tables.contains(#[trigger] frame_number(a)),
    ensures
        (State { labels: Labels { vmcbs: s.labels.vmcbs.insert(vmcb), ..s.labels }, ..s }).safe(),
{
    let t = State { labels: Labels { vmcbs: s.labels.vmcbs.insert(vmcb), ..s.labels }, ..s };
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    assert forall|w: PhysAddr, a: PhysAddr| #[trigger]
        t.labels.vmcbs.contains(w) && w <= a < w + PAGE implies !t.labels.tables.contains(
        #[trigger] frame_number(a),
    ) by {
        if w != vmcb {
            assert(s.labels.vmcbs.contains(w));
        }
    }
    lemma_relabeled(s, t);
}

/// Ending a page's label as one of hv's VMCBs keeps a safe state safe, though a processor may
/// still run an SVM guest on it, as far as the state tells: the label lags the guest's #VMEXIT
/// until a VM instruction's environment steps take it.
pub proof fn lemma_unclaim(s: State, vmcb: PhysAddr)
    requires
        s.safe(),
    ensures
        (State { labels: Labels { vmcbs: s.labels.vmcbs.remove(vmcb), ..s.labels }, ..s }).safe(),
{
    let t = State { labels: Labels { vmcbs: s.labels.vmcbs.remove(vmcb), ..s.labels }, ..s };
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    lemma_relabeled(s, t);
}

/// Taking back a region that the hardware no longer uses (`State::reclaimable`), and that isn't a
/// VMCS that's active on a processor, keeps a safe state safe.
pub proof fn lemma_reclaim(s: State, base: PhysAddr)
    requires
        s.safe(),
        s.owned.contains_key(base),
        s.reclaimable(base),
        s.vmcss.contains_key(base) ==> s.vmcss[base].active is None,
    ensures
        (State { owned: s.owned.remove(base), vmcss: s.vmcss.remove(base), ..s }).safe(),
{
    let t = State { owned: s.owned.remove(base), vmcss: s.vmcss.remove(base), ..s };
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies current_ok(t, c) by {
        assert(current_ok(s, c));
    }
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        assert(current_ok(s, c));
    }
    assert forall|b: PhysAddr, a: PhysAddr| #[trigger]
        t.owned.contains_key(b) && b <= a < b + t.owned[b].size implies !t.labels.tables.contains(
        #[trigger] frame_number(a),
    ) by {
        assert(s.owned.contains_key(b));
    }
    lemma_aux_intro(t);
}

/// Committing processor `c` to a VMRUN with ASID `asid` that flushes nothing (`Labels`) keeps a
/// safe state safe if what `c` caches under `asid` keeps within the tables' frames.
pub proof fn lemma_commit(s: State, c: CpuId, asid: u32)
    requires
        s.safe(),
        s.asid_ok(c, asid),
    ensures
        (State {
            labels: Labels { committed: s.labels.committed.insert((c, asid)), ..s.labels },
            ..s
        }).safe(),
{
    let t = State {
        labels: Labels { committed: s.labels.committed.insert((c, asid)), ..s.labels },
        ..s
    };
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    lemma_relabeled(s, t);
}

/// Ending processor `c`'s commitment to a VMRUN with ASID `asid` keeps a safe state safe.
pub proof fn lemma_uncommit(s: State, c: CpuId, asid: u32)
    requires
        s.safe(),
    ensures
        (State {
            labels: Labels { committed: s.labels.committed.remove((c, asid)), ..s.labels },
            ..s
        }).safe(),
{
    let t = State {
        labels: Labels { committed: s.labels.committed.remove((c, asid)), ..s.labels },
        ..s
    };
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    lemma_relabeled(s, t);
}

/// A safe state stays safe with labels that differ only in hv's VMCBs, which hold no frame of the
/// tables, and in the commitments, under each of whose ASIDs the committed processor's mappings
/// keep within the tables' frames.
proof fn lemma_relabeled(s: State, t: State)
    requires
        s.safe(),
        t.t1(),
        t == (State { labels: t.labels, ..s }),
        t.labels == (Labels { vmcbs: t.labels.vmcbs, committed: t.labels.committed, ..s.labels }),
        t.vmcbs_ok(),
        forall|c: CpuId, asid: u32| #[trigger]
            t.labels.committed.contains((c, asid)) && !s.labels.committed.contains((c, asid))
                ==> t.asid_ok(c, asid),
    ensures
        t.safe(),
{
    lemma_aux(s);
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        assert forall|asid: u32| #[trigger]
            t.labels.committed.contains((c, asid)) implies t.asid_ok(c, asid) by {
            if s.labels.committed.contains((c, asid)) {
                assert(s.asid_ok(c, asid));
            }
        }
    }
    lemma_aux_intro(t);
}

} // verus!
