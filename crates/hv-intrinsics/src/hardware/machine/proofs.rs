// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that what the machine's invariant keeps of the hardware (`holds`) holds when hv starts,
//! and that steps of the hardware's own and hv's, relabeling, giving the hardware memory, and each
//! VM instruction keep it, given the fragments that the caller holds.

use vstd::prelude::*;

use super::*;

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

/// Giving the hardware a region that holds no frame of the tables keeps what the machine's
/// invariant keeps, with the region's receipt.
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
            base <= a < base + region.size ==> !s.labels.tables.contains(
                #[trigger] frame_number(a),
            ),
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
    admit();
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
    admit();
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
    admit();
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
    admit();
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
    admit();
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
    admit();
}

/// A VM entry with the controls that the processor wrote (`entry_ready`), on the EPT that they
/// name, which it leases, after steps of the hardware's own and hv's, keeps what the machine's
/// invariant keeps, with what the processor wrote that the guest's run keeps (`entered`).
pub(super) proof fn lemma_vm_entry_after(
    s: State,
    t: State,
    c: CpuId,
    resume: bool,
    r: Result<VmxEntry, VmFail>,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.vm_entry_after(t, c, resume, r),
        ws.contains_key(c),
        entry_ready(ws[c]),
        s.labels.leased.contains((Root::Ept(ws[c][FIELD_EPTP]), c)),
    ensures
        holds(t, ws.insert(c, entered(ws[c], r)), rs, cs),
{
    admit();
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
    admit();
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
    admit();
}

/// A VMRUN of one of hv's VMCBs, with nested paging on a table that the processor leases and an
/// ASID other than 0, and with a host save area that the hardware owns, after steps of the
/// hardware's own and hv's, keeps what the machine's invariant keeps, with nothing written on the
/// processor.
pub(super) proof fn lemma_svm_entry_after(
    s: State,
    t: State,
    c: CpuId,
    vmcb: PhysAddr,
    host: PhysAddr,
    controls: SvmControls,
    hsave: PhysAddr,
    r: SvmEntry,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
)
    requires
        holds(s, ws, rs, cs),
        s.svm_entry_after(t, c, vmcb, host, controls, hsave, r),
        ws.contains_key(c),
        controls.nested,
        controls.asid != 0,
        s.labels.leased.contains((Root::Npt(controls.ncr3), c)),
        cs.contains_key(vmcb),
        rs.contains_key(hsave),
        rs[hsave].region.purpose == Purpose::HostSave,
        rs[hsave].region.size >= PAGE,
    ensures
        holds(t, ws.insert(c, Map::empty()), rs, cs),
{
    admit();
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
    admit();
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
    admit();
}

} // verus!
