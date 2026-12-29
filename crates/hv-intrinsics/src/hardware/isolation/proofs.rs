// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that `State::safe` holds when hv starts, and that the hardware's steps, hv's steps
//! without the token, and each VM instruction keep it, given what `machine` holds of the
//! hardware.

use vstd::prelude::*;

pub use self::env::lemma_hv_reg_step;
use self::env::{env_step_at, lemma_env_trace};
use self::state::*;
use self::theorems::lemma_lands_eq;
pub use self::theorems::{lemma_inv, lemma_svm_icr, lemma_vmx_icr};
use super::super::*;
use super::nested::{lemma_svm_tlb_empty_ok, lemma_svm_tlb_evicts_ok};
use super::*;

mod env;
mod state;
mod theorems;

verus! {

/// hv starts in a safe state: it has no guests, and keeps every frame for itself.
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

/// Whether the current VMCS of processor `c`, if it has one, has controls that a VM entry may
/// run a guest with as `State::guest_ok` says: within the model, on an EPT that `c` leases, with
/// the controls that T5 wants, and the bit of the MSR bitmaps that makes the guest's writes of the
/// x2APIC ICR exit in a frame of the filters.
pub open spec fn vmx_entry_ok(s: State, c: CpuId) -> bool {
    s.cpus[c].current_vmcs() matches Some(v) ==> {
        let controls = s.vmcss[v].controls();
        &&& controls_modeled(controls)
        &&& s.labels.leased.contains((Root::Ept(controls.eptp), c))
        &&& controls.nmi_exiting()
        &&& s.labels.children.contains(Root::Ept(controls.eptp))
            ==> controls.external_interrupt_exiting()
        &&& msr_access_exits(s.mem, controls, MSR_X2APIC_ICR, true)
        &&& controls.msr_bitmaps() ==> s.labels.filters.contains(
            frame_number(vmx_icr_word(controls.msr_bitmap)),
        )
    }
}

/// A VM entry keeps a safe state safe if the current VMCS's controls are as `vmx_entry_ok` says.
pub proof fn lemma_vm_entry(s: State, t: State, c: CpuId, resume: bool, r: Result<VmxEntry, VmFail>)
    requires
        s.safe(),
        s.vm_entry(t, c, resume, r),
        vmx_entry_ok(s, c),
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

/// Whether VMRUN of the VMCB at `vmcb` on processor `c` may run a guest as `State::guest_ok`
/// says, and leave what `c` caches as `State::cached_ok` does: its controls turn on nested paging,
/// with an ASID other than 0 and a root that `c` leases, the controls that T5 wants, and the bit
/// of the MSR permission map that makes the guest's writes of the x2APIC ICR exit in a frame of
/// the filters; their TLB control flushes every ASID's mappings, or hv has committed `c` to the
/// VMRUN (`Labels`), and to no other nested root with the ASID; the VMCB is one of hv's; and the
/// hardware owns the processor's host save area.
pub open spec fn svm_entry_ok(s: State, c: CpuId, vmcb: PhysAddr) -> bool {
    let controls = svm_controls(s.mem, vmcb);
    &&& controls.nested
    &&& controls.asid != 0
    &&& s.labels.leased.contains((Root::Npt(controls.ncr3), c))
    &&& controls.nmi
    &&& s.labels.children.contains(Root::Npt(controls.ncr3)) ==> controls.intr
    &&& svm_msr_write_exits(s.mem, controls, MSR_X2APIC_ICR)
    &&& s.labels.filters.contains(frame_number(svm_icr_word(controls.msrpm)))
    &&& forall|ncr3: u64| #[trigger]
        s.labels.committed.contains((c, controls.asid, ncr3)) ==> ncr3 == controls.ncr3
    &&& controls.tlb_control == 1 || s.labels.committed.contains((c, controls.asid, controls.ncr3))
    &&& s.labels.vmcbs.contains(vmcb)
    &&& s.owns(s.cpus[c].hsave_pa, Purpose::HostSave, PAGE)
}

/// A VMRUN keeps a safe state safe if it runs the VMCB as `svm_entry_ok` says.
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
        svm_entry_ok(s, c, vmcb),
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
            let lands = s.labels.lands(Root::Npt(controls.ncr3));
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
                        lands,
                        q.svm_tlb,
                        controls.asid,
                    );
                } else {
                    assert(s.asid_ok(c, controls.asid, controls.ncr3));
                    lemma_svm_tlb_evicts_ok(
                        s.mem,
                        s.npt_caps,
                        s.labels.tables,
                        lands,
                        p.svm_tlb,
                        q.svm_tlb,
                        controls.asid,
                    );
                }
                assert(entered_ok(u, c));
            }
            lemma_cached_evicts(s, u, c);
            assert(u.guest_ok(c));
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
    lemma_lands_eq(s.labels, t.labels);
    assert forall|r: Root| #[trigger] t.labels.roots.contains(r) implies t.root_ok(r) by {
        assert(s.root_ok(r));
    }
    assert forall|d: CpuId| #![trigger t.cpu_ok(d)] t.cpus.contains_key(d) implies t.cpu_ok(d) by {
        assert(s.cpu_ok(d));
        assert(s.cached_ok(d));
        let p = s.cpus[d];
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((d, asid, ncr3)) implies t.asid_ok(d, asid, ncr3) by {
            assert(s.asid_ok(d, asid, ncr3));
        }
    }
    lemma_aux_intro(t);
}

/// Giving the hardware a region in frames that hv keeps for itself, which holds no frame of the
/// tables or the filters, keeps a safe state safe, though the region's contents become unknown.
pub proof fn lemma_give(s: State, t: State, base: PhysAddr, region: Region)
    requires
        s.safe(),
        !s.owned.contains_key(base),
        forall|a: PhysAddr|
            base <= a < base + region.size ==> {
                &&& !s.labels.tables.contains(#[trigger] frame_number(a))
                &&& !s.labels.filters.contains(frame_number(a))
                &&& (s.labels.frames)(frame_number(a)) is Hv
            },
        t == (State { owned: s.owned.insert(base, region), mem: t.mem, ..s }),
        forall|a: PhysAddr| #[trigger] (t.mem)(a) != (s.mem)(a) ==> base <= a < base + region.size,
    ensures
        t.safe(),
{
    let u = State { owned: s.owned.insert(base, region), ..s };
    lemma_aux(s);
    assert forall|b: PhysAddr, a: PhysAddr| #[trigger]
        u.owned.contains_key(b) && b <= a < b + u.owned[b].size implies {
        &&& !u.labels.tables.contains(#[trigger] frame_number(a))
        &&& !u.labels.filters.contains(frame_number(a))
        &&& (u.labels.frames)(frame_number(a)) is Hv
    } by {
        if b != base {
            assert(s.owned.contains_key(b));
        }
    }
    assert forall|d: CpuId| #![trigger u.cpu_ok(d)] u.cpus.contains_key(d) implies u.cpu_ok(d) by {
        assert(s.cpu_ok(d));
    }
    lemma_aux_intro(u);
    assert(agree_on(u.mem, t.mem, u.labels.tables));
    assert(agree_on(u.mem, t.mem, u.labels.filters));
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

/// Labeling a page in a frame that hv keeps for itself, which holds no frame of the tables or the
/// filters, as one of hv's VMCBs keeps a safe state safe.
pub proof fn lemma_claim(s: State, vmcb: PhysAddr)
    requires
        s.safe(),
        forall|a: PhysAddr|
            vmcb <= a < vmcb + PAGE ==> {
                &&& !s.labels.tables.contains(#[trigger] frame_number(a))
                &&& !s.labels.filters.contains(frame_number(a))
                &&& (s.labels.frames)(frame_number(a)) is Hv
            },
    ensures
        (State { labels: Labels { vmcbs: s.labels.vmcbs.insert(vmcb), ..s.labels }, ..s }).safe(),
{
    let t = State { labels: Labels { vmcbs: s.labels.vmcbs.insert(vmcb), ..s.labels }, ..s };
    lemma_aux(s);
    assert forall|w: PhysAddr, a: PhysAddr| #[trigger]
        t.labels.vmcbs.contains(w) && w <= a < w + PAGE implies {
        &&& !t.labels.tables.contains(#[trigger] frame_number(a))
        &&& !t.labels.filters.contains(frame_number(a))
        &&& (t.labels.frames)(frame_number(a)) is Hv
    } by {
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
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies current_ok(t, c) by {
        assert(current_ok(s, c));
    }
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        assert(current_ok(s, c));
    }
    assert forall|b: PhysAddr, a: PhysAddr| #[trigger]
        t.owned.contains_key(b) && b <= a < b + t.owned[b].size implies {
        &&& !t.labels.tables.contains(#[trigger] frame_number(a))
        &&& !t.labels.filters.contains(frame_number(a))
        &&& (t.labels.frames)(frame_number(a)) is Hv
    } by {
        assert(s.owned.contains_key(b));
    }
    lemma_aux_intro(t);
}

/// Committing processor `c`, which runs hv, to a VMRUN on nested root `ncr3` with ASID `asid` that
/// flushes nothing (`Labels`), in place of any commitment that it had, keeps a safe state safe if
/// what `c` caches under `asid` reaches only frames that the guest of `ncr3` may reach.
pub proof fn lemma_commit(s: State, c: CpuId, asid: u32, ncr3: u64)
    requires
        s.safe(),
        s.hosts(c),
        s.asid_ok(c, asid, ncr3),
    ensures
        (State {
            labels: Labels {
                committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c).insert(
                    (c, asid, ncr3),
                ),
                ..s.labels
            },
            ..s
        }).safe(),
{
    let t = State {
        labels: Labels {
            committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c).insert(
                (c, asid, ncr3),
            ),
            ..s.labels
        },
        ..s
    };
    lemma_aux(s);
    lemma_relabeled(s, t);
}

/// Ending processor `c`'s commitment to a VMRUN that flushes nothing keeps a safe state safe.
pub proof fn lemma_uncommit(s: State, c: CpuId)
    requires
        s.safe(),
    ensures
        (State {
            labels: Labels {
                committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c),
                ..s.labels
            },
            ..s
        }).safe(),
{
    let t = State {
        labels: Labels {
            committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c),
            ..s.labels
        },
        ..s
    };
    lemma_aux(s);
    lemma_relabeled(s, t);
}

/// A safe state stays safe with labels that differ only in hv's VMCBs, which are in frames that
/// hv keeps for itself, and hold no frame of the tables or the filters, and in the commitments,
/// each new one of a processor that runs hv, under whose ASID its mappings reach only frames that
/// the guest of the committed nested root may reach.
proof fn lemma_relabeled(s: State, t: State)
    requires
        s.safe(),
        t == (State { labels: t.labels, ..s }),
        t.labels == (Labels { vmcbs: t.labels.vmcbs, committed: t.labels.committed, ..s.labels }),
        t.vmcbs_ok(),
        forall|c: CpuId, asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((c, asid, ncr3)) ==> s.labels.committed.contains(
                (c, asid, ncr3),
            ) || (s.hosts(c) && s.asid_ok(c, asid, ncr3)),
    ensures
        t.safe(),
{
    lemma_aux(s);
    lemma_lands_eq(s.labels, t.labels);
    assert forall|r: Root| #[trigger] t.labels.roots.contains(r) implies t.root_ok(r) by {
        assert(s.root_ok(r));
    }
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        let p = s.cpus[c];
        if let Activity::SvmGuest { entered: true, controls, .. } = p.activity {
            assert(s.asid_ok(c, controls.asid, controls.ncr3));
            assert forall|ncr3: u64| #[trigger]
                t.labels.committed.contains((c, controls.asid, ncr3)) implies ncr3
                == controls.ncr3 by {
                assert(s.labels.committed.contains((c, controls.asid, ncr3)));
            }
        }
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((c, asid, ncr3)) implies t.asid_ok(c, asid, ncr3) by {
            if s.labels.committed.contains((c, asid, ncr3)) {
                assert(s.asid_ok(c, asid, ncr3));
            }
        }
    }
    lemma_aux_intro(t);
}

} // verus!
