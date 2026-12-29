// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that what the machine's invariant keeps of the hardware (`holds`) holds when hv starts,
//! and that steps of the hardware's own and hv's, relabeling, giving the hardware memory and
//! taking it back, and each VM instruction keep it, given the fragments that the caller holds.

use vstd::prelude::*;

use super::*;
use crate::hardware::isolation::proofs::{
    lemma_svm_icr, lemma_vmx_icr, svm_entry_ok, vmx_entry_ok,
};
use crate::hardware::{Labels, svm_controls};

verus! {

/// Steps of the hardware's own and hv's without the token keep what the machine's invariant
/// keeps, and what `env_keeps` names.
pub(super) proof fn lemma_env_holds(
    s: State,
    t: State,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.environment_steps(t),
    ensures
        holds(t, ws, rs, cs),
        s.env_keeps(t),
{
    crate::hardware::isolation::proofs::lemma_env_steps(s, t);
    assert forall|c: CpuId| #[trigger] ws.contains_key(c) implies t.cpus.contains_key(c)
        && written_ok(t, c, ws[c]) by {
        assert(s.cpus.contains_key(c));
        assert(s.cpu_keeps(t, c));
        assert forall|f: u32| #[trigger] ws[c].contains_key(f) implies field_ok(
            t,
            c,
            f,
            ws[c][f],
        ) by {
            assert(field_ok(s, c, f, ws[c][f]));
            let v = s.cpus[c].current_vmcs()->Some_0;
            assert(t.cpus[c].current_vmcs() == Some(v));
            if runs_guest(s.cpus[c]) {
                assert(exit_keeps(f));
            }
        }
    }
    assert forall|v: PhysAddr| #[trigger]
        t.vmcss.contains_key(v) && t.vmcss[v].active is Some implies rs.contains_key(v)
        && rs[v].active == t.vmcss[v].active by {
        assert(s.vmcss.contains_key(v));
    }
}

/// Giving the hardware a region in frames that hv keeps for itself, which holds no frame of the
/// tables or the filters, keeps what the machine's invariant keeps, with the region's receipt.
pub(super) proof fn lemma_give_holds(
    s: State,
    t: State,
    base: PhysAddr,
    region: Region,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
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
        !rs.contains_key(base),
        holds(t, ws, rs.insert(base, Owned { region, active: None }), cs),
{
    crate::hardware::isolation::proofs::lemma_give(s, t, base, region);
    let rs2 = rs.insert(base, Owned { region, active: None });
    assert forall|c: CpuId| #[trigger] ws.contains_key(c) implies t.cpus.contains_key(c)
        && written_ok(t, c, ws[c]) by {
        assert forall|f: u32| #[trigger] ws[c].contains_key(f) implies field_ok(
            t,
            c,
            f,
            ws[c][f],
        ) by {
            assert(field_ok(s, c, f, ws[c][f]));
        }
    }
    assert forall|b: PhysAddr| #[trigger] rs2.contains_key(b) implies t.owned.contains_key(b)
        && t.owned[b] == rs2[b].region by {
        if b != base {
            assert(rs.contains_key(b));
        }
    }
    assert forall|v: PhysAddr| #[trigger]
        t.vmcss.contains_key(v) && t.vmcss[v].active is Some implies rs2.contains_key(v)
        && rs2[v].active == t.vmcss[v].active by {
        assert(rs.contains_key(v));
    }
}

/// Changing only the labels, to a safe state that keeps each VMCB of hv's, keeps what the
/// machine's invariant keeps.
pub(super) proof fn lemma_relabel_holds(
    s: State,
    t: State,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        t.safe(),
        t == (State { labels: t.labels, ..s }),
        s.labels.vmcbs.subset_of(t.labels.vmcbs),
    ensures
        holds(t, ws, rs, cs),
{
    assert forall|c: CpuId| #[trigger] ws.contains_key(c) implies t.cpus.contains_key(c)
        && written_ok(t, c, ws[c]) by {
        assert forall|f: u32| #[trigger] ws[c].contains_key(f) implies field_ok(
            t,
            c,
            f,
            ws[c][f],
        ) by {
            assert(field_ok(s, c, f, ws[c][f]));
        }
    }
    assert forall|b: PhysAddr| #[trigger] cs.contains_key(b) implies t.labels.vmcbs.contains(b) by {
        assert(s.labels.vmcbs.contains(b));
    }
}

/// Claiming one of hv's VMCBs keeps what the machine's invariant keeps.
pub(super) proof fn lemma_claim_holds(
    t: State,
    vmcb: PhysAddr,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(t, ws, rs, cs),
        t.labels.vmcbs.contains(vmcb),
    ensures
        holds(t, ws, rs, cs.insert(vmcb, ())),
{
}

/// Ending the claim of one of hv's VMCBs, to a safe state, keeps what the machine's invariant
/// keeps, without the claim.
pub(super) proof fn lemma_unclaim_holds(
    s: State,
    t: State,
    vmcb: PhysAddr,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        t.safe(),
        t == (State { labels: Labels { vmcbs: s.labels.vmcbs.remove(vmcb), ..s.labels }, ..s }),
    ensures
        holds(t, ws, rs, cs.remove(vmcb)),
{
    assert forall|c: CpuId| #[trigger] ws.contains_key(c) implies t.cpus.contains_key(c)
        && written_ok(t, c, ws[c]) by {
        assert forall|f: u32| #[trigger] ws[c].contains_key(f) implies field_ok(
            t,
            c,
            f,
            ws[c][f],
        ) by {
            assert(field_ok(s, c, f, ws[c][f]));
        }
    }
    assert forall|b: PhysAddr| #[trigger]
        cs.remove(vmcb).contains_key(b) implies t.labels.vmcbs.contains(b) by {
        assert(s.labels.vmcbs.contains(b));
    }
}

/// Taking back the region of a VMCS that's active on no processor, as its receipt in `rs` says,
/// to a safe state, keeps what the machine's invariant keeps, without the receipt.
pub(super) proof fn lemma_reclaim_holds(
    s: State,
    t: State,
    base: PhysAddr,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        rs.contains_key(base),
        rs[base].active is None,
        t.safe(),
        t == (State { owned: s.owned.remove(base), vmcss: s.vmcss.remove(base), ..s }),
    ensures
        holds(t, ws, rs.remove(base), cs),
{
    assert forall|c: CpuId| #[trigger] ws.contains_key(c) implies t.cpus.contains_key(c)
        && written_ok(t, c, ws[c]) by {
        assert forall|f: u32| #[trigger] ws[c].contains_key(f) implies field_ok(
            t,
            c,
            f,
            ws[c][f],
        ) by {
            assert(field_ok(s, c, f, ws[c][f]));
            let v = s.cpus[c].current_vmcs()->Some_0;
            assert(s.vmcss[v].active == Some(c));
            assert(v != base);
        }
    }
    let rs2 = rs.remove(base);
    assert forall|b: PhysAddr| #[trigger] rs2.contains_key(b) implies t.owned.contains_key(b)
        && t.owned[b] == rs2[b].region by {
        assert(rs.contains_key(b));
    }
    assert forall|v: PhysAddr| #[trigger]
        t.vmcss.contains_key(v) && t.vmcss[v].active is Some implies rs2.contains_key(v)
        && rs2[v].active == t.vmcss[v].active by {
        assert(s.vmcss.contains_key(v));
    }
}

/// What the machine's invariant keeps holds when hv starts, with nothing written, given, or
/// claimed.
pub(super) proof fn lemma_booted_holds(
    s: State,
    bsp: CpuId,
    tables: PhysAddr,
    size: nat,
    ws: Map<CpuId, Map<u32, u64>>,
)
    requires
        s.booted(bsp, tables, size),
        s.safe(),
        forall|c: CpuId| #[trigger]
            ws.contains_key(c) ==> s.cpus.contains_key(c) && ws[c] == Map::<u32, u64>::empty(),
    ensures
        holds(s, ws, Map::empty(), Map::empty()),
{
    assert forall|v: PhysAddr| !#[trigger] s.vmcss.contains_key(v) by {
        assert(s.vmcss.dom().is_empty());
        assert(!s.vmcss.dom().contains(v));
    }
}

/// A step to a safe state that keeps the regions that the hardware owns, hv's VMCBs, each
/// processor's activity and current VMCS, and the VMCSs, with their activity and the fields that
/// hv tracks (`tracked_field`), keeps what the machine's invariant keeps.
proof fn lemma_steady_holds(
    s: State,
    t: State,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        t.safe(),
        t.owned == s.owned,
        t.labels.vmcbs == s.labels.vmcbs,
        forall|d: CpuId| #[trigger]
            s.cpus.contains_key(d) ==> {
                &&& t.cpus.contains_key(d)
                &&& t.cpus[d].activity == s.cpus[d].activity
                &&& t.cpus[d].current_vmcs() == s.cpus[d].current_vmcs()
            },
        forall|v: PhysAddr| #[trigger] t.vmcss.contains_key(v) ==> s.vmcss.contains_key(v),
        forall|v: PhysAddr| #[trigger]
            s.vmcss.contains_key(v) ==> t.vmcss.contains_key(v) && t.vmcss[v].active
                == s.vmcss[v].active,
        forall|v: PhysAddr, f: u32|
            #![trigger (t.vmcss[v].fields)(f)]
            s.vmcss.contains_key(v) && tracked_field(f) ==> (t.vmcss[v].fields)(f) == (
            s.vmcss[v].fields)(f),
    ensures
        holds(t, ws, rs, cs),
{
    assert forall|d: CpuId| #[trigger] ws.contains_key(d) implies t.cpus.contains_key(d)
        && written_ok(t, d, ws[d]) by {
        assert(s.cpus.contains_key(d));
        assert forall|f: u32| #[trigger] ws[d].contains_key(f) implies field_ok(
            t,
            d,
            f,
            ws[d][f],
        ) by {
            assert(field_ok(s, d, f, ws[d][f]));
            let v = s.cpus[d].current_vmcs()->Some_0;
            assert((t.vmcss[v].fields)(f) == (s.vmcss[v].fields)(f));
        }
    }
    assert forall|v: PhysAddr| #[trigger]
        t.vmcss.contains_key(v) && t.vmcss[v].active is Some implies rs.contains_key(v)
        && rs[v].active == t.vmcss[v].active by {
        assert(s.vmcss.contains_key(v));
    }
}

/// A VMX instruction that fails, to a safe state, keeps what the machine's invariant keeps: it
/// writes only the VM-instruction error field, which hv doesn't track.
proof fn lemma_vm_failed_holds(
    s: State,
    t: State,
    c: CpuId,
    fail: VmFail,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vm_failed(t, c, fail),
        t.safe(),
    ensures
        holds(t, ws, rs, cs),
{
    lemma_steady_holds(s, t, ws, rs, cs);
}

/// A step that keeps each processor but `c`, and the fields of each VMCS that's active on one of
/// them, keeps what each of them wrote, with `w` as what `c` wrote, which its current VMCS holds.
proof fn lemma_writtens_ok(
    s: State,
    t: State,
    c: CpuId,
    w: Map<u32, u64>,
    ws: Map<CpuId, Map<u32, u64>>,
)
    requires
        writtens_ok(s, ws),
        s.currents_ok(),
        t.cpus.contains_key(c),
        written_ok(t, c, w),
        forall|d: CpuId| #[trigger]
            s.cpus.contains_key(d) && d != c ==> t.cpus.contains_key(d) && t.cpus[d] == s.cpus[d],
        forall|v: PhysAddr| #[trigger]
            s.vmcss.contains_key(v) && s.vmcss[v].active is Some && s.vmcss[v].active != Some(c)
                ==> t.vmcss.contains_key(v) && t.vmcss[v].fields == s.vmcss[v].fields,
    ensures
        writtens_ok(t, ws.insert(c, w)),
{
    assert forall|d: CpuId| #[trigger] ws.insert(c, w).contains_key(d) implies t.cpus.contains_key(
        d,
    ) && written_ok(t, d, ws.insert(c, w)[d]) by {
        if d != c {
            assert(ws.contains_key(d));
            assert(s.cpus.contains_key(d));
            assert forall|f: u32| #[trigger] ws[d].contains_key(f) implies field_ok(
                t,
                d,
                f,
                ws[d][f],
            ) by {
                assert(field_ok(s, d, f, ws[d][f]));
                let v = s.cpus[d].current_vmcs()->Some_0;
                assert(s.vmcss[v].active == Some(d));
            }
        }
    }
}

/// A step that keeps the regions that the hardware owns, and after which each active VMCS was
/// active on the same processor before it, keeps what the regions in `rs` say.
proof fn lemma_regions_ok(s: State, t: State, rs: Map<PhysAddr, Owned>)
    requires
        regions_ok(s, rs),
        t.owned == s.owned,
        forall|v: PhysAddr| #[trigger]
            t.vmcss.contains_key(v) && t.vmcss[v].active is Some ==> s.vmcss.contains_key(v)
                && s.vmcss[v].active == t.vmcss[v].active,
    ensures
        regions_ok(t, rs),
{
    assert forall|v: PhysAddr| #[trigger]
        t.vmcss.contains_key(v) && t.vmcss[v].active is Some implies rs.contains_key(v)
        && rs[v].active == t.vmcss[v].active by {
        assert(s.vmcss.contains_key(v));
    }
}

/// A VMCS whose region is in `rs`, which says that it may be active only on processor `c`, is one
/// that the hardware owns, and that isn't active on another processor, as VMCLEAR and VMPTRLD on
/// `c` need (`isolation::proofs`).
proof fn lemma_vmcs_owned(s: State, c: CpuId, v: PhysAddr, rs: Map<PhysAddr, Owned>)
    requires
        regions_ok(s, rs),
        rs.contains_key(v),
        rs[v].region.purpose == Purpose::Vmcs,
        rs[v].region.size >= PAGE,
        rs[v].active is None || rs[v].active == Some(c),
    ensures
        s.owns(v, Purpose::Vmcs, PAGE),
        crate::hardware::isolation::proofs::not_active_elsewhere(s, c, v),
{
    if s.vmcss.contains_key(v) && s.vmcss[v].active is Some {
        assert(rs[v].active == s.vmcss[v].active);
    }
}

/// Controls that agree on each one that `controls_modeled` reads agree on whether they're within
/// the model.
proof fn lemma_controls_modeled(a: VmcsControls, b: VmcsControls)
    requires
        a.pin == b.pin,
        a.proc1 == b.proc1,
        a.proc2 == b.proc2,
        a.exit == b.exit,
        a.entry == b.entry,
        a.eptp == b.eptp,
        a.exit_msr_store_count == b.exit_msr_store_count,
        a.exit_msr_load_count == b.exit_msr_load_count,
        a.entry_msr_load_count == b.entry_msr_load_count,
    ensures
        controls_modeled(a) == controls_modeled(b),
{
}

/// A processor whose current VMCS holds the controls that it wrote (`entry_ready`) has a current
/// VMCS, whose controls are within the model, with the EPT pointer and the pin-based and primary
/// processor-based controls that it wrote.
proof fn lemma_entry_ready(s: State, c: CpuId, w: Map<u32, u64>)
    requires
        written_ok(s, c, w),
        entry_ready(w),
    ensures
        s.cpus[c].current_vmcs() is Some,
        controls_modeled(s.vmcss[s.cpus[c].current_vmcs()->Some_0].controls()),
        s.vmcss[s.cpus[c].current_vmcs()->Some_0].controls().eptp == w[FIELD_EPTP],
        s.vmcss[s.cpus[c].current_vmcs()->Some_0].controls().pin == written_controls(w).pin,
        s.vmcss[s.cpus[c].current_vmcs()->Some_0].controls().proc1 == written_controls(w).proc1,
{
    assert(field_ok(s, c, FIELD_PIN, w[FIELD_PIN]));
    let v = s.cpus[c].current_vmcs()->Some_0;
    assert(field_ok(s, c, FIELD_PROC, w[FIELD_PROC]));
    assert(field_ok(s, c, FIELD_PROC2, w[FIELD_PROC2]));
    assert(field_ok(s, c, FIELD_EXIT, w[FIELD_EXIT]));
    assert(field_ok(s, c, FIELD_ENTRY, w[FIELD_ENTRY]));
    assert(field_ok(s, c, FIELD_EPTP, w[FIELD_EPTP]));
    assert(field_ok(s, c, FIELD_EXIT_MSR_STORE_COUNT, w[FIELD_EXIT_MSR_STORE_COUNT]));
    assert(field_ok(s, c, FIELD_EXIT_MSR_LOAD_COUNT, w[FIELD_EXIT_MSR_LOAD_COUNT]));
    assert(field_ok(s, c, FIELD_ENTRY_MSR_LOAD_COUNT, w[FIELD_ENTRY_MSR_LOAD_COUNT]));
    lemma_controls_modeled(s.vmcss[v].controls(), written_controls(w));
}

/// VMXON with a VMXON region that the hardware owns, after steps of the hardware's own and hv's,
/// keeps what the machine's invariant keeps.
pub(super) proof fn lemma_vmxon_after(
    s: State,
    t: State,
    c: CpuId,
    region: PhysAddr,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmxon_after(t, c, region, r),
        rs.contains_key(region),
        rs[region].region.purpose == Purpose::Vmxon,
        rs[region].region.size >= PAGE,
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmxon(t, c, region, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_vmxon(mid, t, c, region, r);
    match r {
        Ok(()) => lemma_steady_holds(mid, t, ws, rs, cs),
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// VMXOFF, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps,
/// with nothing written on the processor if it succeeds.
pub(super) proof fn lemma_vmxoff_after(
    s: State,
    t: State,
    c: CpuId,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmxoff_after(t, c, r),
        ws.contains_key(c),
    ensures
        holds(
            t,
            if r is Ok {
                ws.insert(c, Map::empty())
            } else {
                ws
            },
            rs,
            cs,
        ),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmxoff(t, c, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_vmxoff(mid, t, c, r);
    match r {
        Ok(()) => {
            lemma_writtens_ok(mid, t, c, Map::empty(), ws);
            lemma_regions_ok(mid, t, rs);
        },
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// VMCLEAR of a VMCS whose region the hardware owns, and that may be active only on the
/// processor, after steps of the hardware's own and hv's, keeps what the machine's invariant
/// keeps, with nothing written on the processor, and the VMCS inactive, if it succeeds.
pub(super) proof fn lemma_vmclear_after(
    s: State,
    t: State,
    c: CpuId,
    v: PhysAddr,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmclear_after(t, c, v, r),
        ws.contains_key(c),
        rs.contains_key(v),
        rs[v].region.purpose == Purpose::Vmcs,
        rs[v].region.size >= PAGE,
        rs[v].active is None || rs[v].active == Some(c),
    ensures
        holds(
            t,
            if r is Ok {
                ws.insert(c, Map::empty())
            } else {
                ws
            },
            if r is Ok {
                rs.insert(v, Owned { active: None, ..rs[v] })
            } else {
                rs
            },
            cs,
        ),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmclear(t, c, v, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    lemma_vmcs_owned(mid, c, v, rs);
    crate::hardware::isolation::proofs::lemma_vmclear(mid, t, c, v, r);
    match r {
        Ok(()) => {
            let rs2 = rs.insert(v, Owned { active: None, ..rs[v] });
            lemma_writtens_ok(mid, t, c, Map::empty(), ws);
            assert forall|b: PhysAddr| #[trigger] rs2.contains_key(b) implies t.owned.contains_key(
                b,
            ) && t.owned[b] == rs2[b].region by {
                assert(rs.contains_key(b));
            }
            assert forall|u: PhysAddr| #[trigger]
                t.vmcss.contains_key(u) && t.vmcss[u].active is Some implies rs2.contains_key(u)
                && rs2[u].active == t.vmcss[u].active by {
                assert(mid.vmcss.contains_key(u));
            }
        },
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// VMPTRLD of a VMCS whose region the hardware owns, and that may be active only on the
/// processor, after steps of the hardware's own and hv's, keeps what the machine's invariant
/// keeps, with nothing written on the processor, and the VMCS active on it, if it succeeds.
pub(super) proof fn lemma_vmptrld_after(
    s: State,
    t: State,
    c: CpuId,
    v: PhysAddr,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmptrld_after(t, c, v, r),
        ws.contains_key(c),
        rs.contains_key(v),
        rs[v].region.purpose == Purpose::Vmcs,
        rs[v].region.size >= PAGE,
        rs[v].active is None || rs[v].active == Some(c),
    ensures
        holds(
            t,
            if r is Ok {
                ws.insert(c, Map::empty())
            } else {
                ws
            },
            if r is Ok {
                rs.insert(v, Owned { active: Some(c), ..rs[v] })
            } else {
                rs
            },
            cs,
        ),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmptrld(t, c, v, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    lemma_vmcs_owned(mid, c, v, rs);
    crate::hardware::isolation::proofs::lemma_vmptrld(mid, t, c, v, r);
    match r {
        Ok(()) => {
            let rs2 = rs.insert(v, Owned { active: Some(c), ..rs[v] });
            lemma_writtens_ok(mid, t, c, Map::empty(), ws);
            assert forall|b: PhysAddr| #[trigger] rs2.contains_key(b) implies t.owned.contains_key(
                b,
            ) && t.owned[b] == rs2[b].region by {
                assert(rs.contains_key(b));
            }
            assert forall|u: PhysAddr| #[trigger]
                t.vmcss.contains_key(u) && t.vmcss[u].active is Some implies rs2.contains_key(u)
                && rs2[u].active == t.vmcss[u].active by {
                if u != v {
                    assert(mid.vmcss.contains_key(u));
                }
            }
        },
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// VMREAD, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps.
pub(super) proof fn lemma_vmread_after(
    s: State,
    t: State,
    c: CpuId,
    r: Result<u64, VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmread_after(t, c, r),
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmread(t, c, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_vmread(mid, t, c, r);
    // A VMREAD that succeeds changes nothing (`State::unchanged`).
    if let Err(fail) = r {
        lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs);
    }
}

/// VMWRITE, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps,
/// with the field written on the processor if it succeeds (`written_after`).
pub(super) proof fn lemma_vmwrite_after(
    s: State,
    t: State,
    c: CpuId,
    field: u32,
    value: u64,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmwrite_after(t, c, field, value, r),
        ws.contains_key(c),
    ensures
        holds(
            t,
            if r is Ok {
                ws.insert(c, written_after(ws[c], field, value))
            } else {
                ws
            },
            rs,
            cs,
        ),
{
    let mid = choose|mid: State| #[trigger]
        s.environment_steps(mid) && mid.vmwrite(t, c, field, value, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_vmwrite(mid, t, c, field, value, r);
    match r {
        Ok(()) => {
            // The current VMCS is active on the processor, and so on no other.
            let v = mid.cpus[c].current_vmcs()->Some_0;
            assert(mid.cpus.contains_key(c));
            assert(mid.vmcss[v].active == Some(c));
            let w = written_after(ws[c], field, value);
            assert forall|f: u32| #[trigger] w.contains_key(f) implies field_ok(t, c, f, w[f]) by {
                if f != field {
                    assert(ws[c].contains_key(f) && w[f] == ws[c][f]);
                    assert(field_ok(mid, c, f, ws[c][f]));
                }
            }
            lemma_writtens_ok(mid, t, c, w, ws);
            lemma_regions_ok(mid, t, rs);
        },
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// A VM entry with the controls that the processor wrote (`entry_ready`), on the EPT that they
/// name, which it leases, and with the controls that T5 wants (`interrupts_ready`), after steps
/// of the hardware's own and hv's, keeps what the machine's invariant keeps, with what the
/// processor wrote that the guest's run keeps (`entered`).
pub(super) proof fn lemma_vm_entry_after(
    s: State,
    t: State,
    c: CpuId,
    resume: bool,
    child: bool,
    icr: u64,
    r: Result<VmxEntry, VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vm_entry_after(t, c, resume, child, icr, r),
        ws.contains_key(c),
        entry_ready(ws[c]),
        interrupts_ready(ws[c], child, icr),
        s.labels.leased.contains((Root::Ept(ws[c][FIELD_EPTP]), c)),
    ensures
        holds(t, ws.insert(c, entered(ws[c], r)), rs, cs),
{
    let mid = choose|mid: State| #[trigger]
        s.environment_steps(mid) && (mid.vmx_vouched(c, child, icr) && mid.vm_entry(
            t,
            c,
            resume,
            r,
        ));
    lemma_env_holds(s, mid, ws, rs, cs);
    lemma_entry_ready(mid, c, ws[c]);
    // The current VMCS is active on the processor, and so on no other.
    let v = mid.cpus[c].current_vmcs()->Some_0;
    lemma_vmx_icr(mid.mem, mid.vmcss[v].controls());
    assert(vmx_entry_ok(mid, c));
    crate::hardware::isolation::proofs::lemma_vm_entry(mid, t, c, resume, r);
    assert(mid.cpus.contains_key(c));
    assert(mid.vmcss[v].active == Some(c));
    match r {
        Ok(VmxEntry::Exited) => {
            let w = entered(ws[c], r);
            assert forall|f: u32| #[trigger] w.contains_key(f) implies field_ok(t, c, f, w[f]) by {
                assert(ws[c].contains_key(f) && exit_keeps(f) && w[f] == ws[c][f]);
                assert(field_ok(mid, c, f, ws[c][f]));
            }
            lemma_writtens_ok(mid, t, c, w, ws);
            lemma_regions_ok(mid, t, rs);
        },
        _ => {
            assert(ws.insert(c, entered(ws[c], r)) =~= ws);
            lemma_steady_holds(mid, t, ws, rs, cs);
        },
    }
}

/// INVEPT, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps.
pub(super) proof fn lemma_invept_after(
    s: State,
    t: State,
    c: CpuId,
    kind: InveptType,
    eptp: u64,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.invept_after(t, c, kind, eptp, r),
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger]
        s.environment_steps(mid) && mid.invept(t, c, kind, eptp, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_invept(mid, t, c, kind, eptp, r);
    match r {
        Ok(()) => lemma_steady_holds(mid, t, ws, rs, cs),
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// INVVPID, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps.
pub(super) proof fn lemma_invvpid_after(
    s: State,
    t: State,
    c: CpuId,
    kind: InvvpidType,
    vpid: u16,
    addr: u64,
    r: Result<(), VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.invvpid_after(t, c, kind, vpid, addr, r),
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger]
        s.environment_steps(mid) && mid.invvpid(t, c, kind, vpid, addr, r);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_invvpid(mid, t, c, kind, vpid, addr, r);
    match r {
        Ok(()) => lemma_steady_holds(mid, t, ws, rs, cs),
        Err(fail) => lemma_vm_failed_holds(mid, t, c, fail, ws, rs, cs),
    }
}

/// A VMRUN of one of hv's VMCBs, with nested paging on a table that the processor leases, an
/// ASID other than 0, the controls that T5 wants (`svm_interrupts_ready`), and a TLB control that
/// flushes every ASID's mappings, or a commitment of the processor to the VMRUN, and to no other
/// nested root with the ASID, and with a host save area that the hardware owns, after steps of
/// the hardware's own and hv's, keeps what the machine's invariant keeps, with nothing written on
/// the processor.
pub(super) proof fn lemma_svm_entry_after(
    s: State,
    t: State,
    c: CpuId,
    vmcb: PhysAddr,
    host: PhysAddr,
    controls: SvmControls,
    hsave: PhysAddr,
    child: bool,
    icr: u64,
    r: SvmEntry,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.svm_entry_after(t, c, vmcb, host, controls, hsave, child, icr, r),
        ws.contains_key(c),
        controls.nested,
        controls.asid != 0,
        svm_interrupts_ready(controls, child, icr),
        s.labels.leased.contains((Root::Npt(controls.ncr3), c)),
        forall|ncr3: u64| #[trigger]
            s.labels.committed.contains((c, controls.asid, ncr3)) ==> ncr3 == controls.ncr3,
        controls.tlb_control == 1 || s.labels.committed.contains((c, controls.asid, controls.ncr3)),
        cs.contains_key(vmcb),
        rs.contains_key(hsave),
        rs[hsave].region.purpose == Purpose::HostSave,
        rs[hsave].region.size >= PAGE,
    ensures
        holds(t, ws.insert(c, Map::empty()), rs, cs),
{
    let mid = choose|mid: State| #[trigger]
        s.environment_steps(mid) && {
            &&& svm_controls(mid.mem, vmcb) == controls
            &&& mid.cpus[c].hsave_pa == hsave
            &&& mid.svm_vouched(controls, child, icr)
            &&& mid.svm_entry(t, c, vmcb, host, r)
        };
    lemma_env_holds(s, mid, ws, rs, cs);
    assert(mid.owned[hsave] == rs[hsave].region);
    assert(mid.labels.vmcbs.contains(vmcb));
    lemma_svm_icr(mid.mem, controls);
    assert(svm_entry_ok(mid, c, vmcb));
    crate::hardware::isolation::proofs::lemma_svm_entry(mid, t, c, vmcb, host, r);
    lemma_writtens_ok(mid, t, c, Map::empty(), ws);
    lemma_regions_ok(mid, t, rs);
}

/// VMSAVE to one of hv's VMCBs, after steps of the hardware's own and hv's, keeps what the
/// machine's invariant keeps.
pub(super) proof fn lemma_vmsave_after(
    s: State,
    t: State,
    c: CpuId,
    vmcb: PhysAddr,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vmsave_after(t, c, vmcb),
        cs.contains_key(vmcb),
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.vmsave(t, c, vmcb);
    lemma_env_holds(s, mid, ws, rs, cs);
    assert(mid.labels.vmcbs.contains(vmcb));
    crate::hardware::isolation::proofs::lemma_vmsave(mid, t, c, vmcb);
    lemma_steady_holds(mid, t, ws, rs, cs);
}

/// CLGI, after steps of the hardware's own and hv's, keeps what the machine's invariant keeps.
pub(super) proof fn lemma_clgi_after(
    s: State,
    t: State,
    c: CpuId,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.clgi_after(t, c),
    ensures
        holds(t, ws, rs, cs),
{
    let mid = choose|mid: State| #[trigger] s.environment_steps(mid) && mid.clgi(t, c);
    lemma_env_holds(s, mid, ws, rs, cs);
    crate::hardware::isolation::proofs::lemma_clgi(mid, t, c);
    lemma_steady_holds(mid, t, ws, rs, cs);
}

} // verus!
