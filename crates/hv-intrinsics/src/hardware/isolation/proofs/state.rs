// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the proofs of the steps share: no guest writes the tables' frames, so a step keeps them
//! (`lemma_tables_kept`), and a safe state stays safe with memory that agrees with its own on them
//! (`lemma_mem_transfer`); and a step that changes only the processors and the VMCSs keeps a safe
//! state safe if each processor ends as `State::aux` wants it (`lemma_cpus_step`), as when it
//! changes only one processor (`lemma_one_cpu`).

use vstd::prelude::*;

use super::super::super::*;
use super::super::nested::{
    lemma_npt_root_transfer, lemma_npt_walk_may_write_keeps, lemma_svm_may_access_outside,
    lemma_svm_tlb_evicts_ok, lemma_svm_tlb_ok_transfer,
};
use super::super::walks::{
    lemma_ept_root_transfer, lemma_may_access_outside, lemma_tlb_evicts_ok, lemma_tlb_ok_transfer,
};
use super::super::*;

verus! {

/// Whether processor `c`'s current VMCS, outside the firmware, is a VMCS that's active on it, as
/// `State::currents_ok` says of each processor.
pub open spec fn current_ok(s: State, c: CpuId) -> bool {
    !(s.cpus[c].activity is Firmware) ==> {
        s.cpus[c].current_vmcs() matches Some(v) ==> {
            &&& s.vmcss.contains_key(v)
            &&& s.vmcss[v].active == Some(c)
        }
    }
}

/// Whether the walks from root `r` translate alike in `s` and `t`.
pub open spec fn walks_agree(s: State, t: State, r: Root) -> bool {
    match r {
        Root::Ept(eptp) => forall|gpa: GuestPhysAddr| #[trigger]
            ept_walk(t.mem, t.ept_caps, eptp, gpa) == ept_walk(s.mem, s.ept_caps, eptp, gpa),
        Root::Npt(ncr3) => forall|gpa: GuestPhysAddr| #[trigger]
            npt_walk(t.mem, t.npt_caps, ncr3, gpa) == npt_walk(s.mem, s.npt_caps, ncr3, gpa),
    }
}

/// `State::aux`'s conjuncts.
pub proof fn lemma_aux(s: State)
    requires
        s.aux(),
    ensures
        s.labels_ok(),
        s.roots_ok(),
        s.owned_ok(),
        s.vmcbs_ok(),
        s.cpus_ok(),
{
    reveal(State::aux);
}

/// `State::aux` from its conjuncts.
pub proof fn lemma_aux_intro(s: State)
    requires
        s.labels_ok(),
        s.roots_ok(),
        s.owned_ok(),
        s.vmcbs_ok(),
        s.cpus_ok(),
    ensures
        s.aux(),
{
    reveal(State::aux);
}

/// What a processor caches after INIT keeps within any frames.
pub proof fn lemma_no_mappings_ok(
    mem: PhysMem,
    ept_caps: EptCaps,
    npt_caps: NptCaps,
    tables: Set<FrameNumber>,
)
    ensures
        forall|eptp: u64| #[trigger] tlb_ok(mem, ept_caps, tables, no_mappings(), eptp),
        forall|asid: u32| #[trigger] svm_tlb_ok(mem, npt_caps, tables, no_svm_mappings(), asid),
{
    reveal(tlb_ok);
    reveal(svm_tlb_ok);
}

/// A root that a processor leases keeps its walks within the tables' frames.
pub proof fn lemma_leased_root(s: State, r: Root, c: CpuId)
    requires
        s.aux(),
        s.labels.leased.contains((r, c)),
    ensures
        s.labels.roots.contains(r),
        s.root_ok(r),
{
    lemma_aux(s);
}

/// A guest's write reaches no word of the tables' frames, but for a nested walk's update of their
/// accessed and dirty flags, which leaves the word as it is.
pub proof fn lemma_guest_write_keeps(s: State, c: CpuId, a: PhysAddr, v: u64)
    requires
        s.aux(),
        s.cpus.contains_key(c),
        s.guest_writes(c, a, v),
        s.labels.tables.contains(frame_number(a)),
    ensures
        v == (s.mem)(a),
{
    lemma_aux(s);
    let p = s.cpus[c];
    assert(s.cpu_ok(c));
    match p.activity {
        Activity::Guest => {
            let controls = s.vmcss[p.current_vmcs()->Some_0].controls();
            lemma_leased_root(s, Root::Ept(controls.eptp), c);
            lemma_may_access_outside(
                s.mem,
                s.ept_caps,
                s.labels.tables,
                p.tlb,
                vmx_context(controls),
                a,
                AccessKind::Write,
            );
        },
        Activity::SvmGuest { controls, .. } => {
            let ctx = svm_context(controls);
            lemma_leased_root(s, Root::Npt(controls.ncr3), c);
            if svm_may_access(s.mem, s.npt_caps, p.svm_tlb, ctx, a, AccessKind::Write) {
                lemma_svm_may_access_outside(
                    s.mem,
                    s.npt_caps,
                    s.labels.tables,
                    p.svm_tlb,
                    ctx,
                    a,
                    AccessKind::Write,
                );
            } else {
                lemma_npt_walk_may_write_keeps(
                    s.mem,
                    s.npt_caps,
                    s.labels.tables,
                    p.svm_tlb,
                    ctx,
                    a,
                    v,
                );
            }
        },
        _ => {},
    }
}

/// A step that changes memory as `State::mem_changes` says, with `extra` outside the tables'
/// frames, keeps the tables' frames.
pub proof fn lemma_tables_kept(s: State, t: State, extra: spec_fn(PhysAddr) -> bool)
    requires
        s.aux(),
        s.mem_changes(t, extra),
        forall|a: PhysAddr| #[trigger] extra(a) ==> !s.labels.tables.contains(frame_number(a)),
    ensures
        agree_on(s.mem, t.mem, s.labels.tables),
{
    assert forall|a: PhysAddr| #[trigger] s.labels.tables.contains(frame_number(a)) implies (s.mem)(
        a,
    ) == (t.mem)(a) by {
        if (t.mem)(a) != (s.mem)(a) {
            assert(extra(a) || s.may_change(t, a));
            let c = choose|c: CpuId| #[trigger]
                s.cpus.contains_key(c) && s.guest_writes(c, a, (t.mem)(a));
            lemma_guest_write_keeps(s, c, a, (t.mem)(a));
        }
    }
}

/// Whether a root reaches a frame in `t` as in `s`, if its walks translate alike.
pub proof fn lemma_reaches_eq(s: State, t: State, r: Root, a: PhysAddr)
    requires
        walks_agree(s, t, r),
    ensures
        t.reaches(r, a) == s.reaches(r, a),
{
    if t.reaches(r, a) {
        let gpa = choose|gpa: GuestPhysAddr| #[trigger] t.walk_reaches(t.mem, r, gpa, a);
        assert(s.walk_reaches(s.mem, r, gpa, a));
    }
    if s.reaches(r, a) {
        let gpa = choose|gpa: GuestPhysAddr| #[trigger] s.walk_reaches(s.mem, r, gpa, a);
        assert(t.walk_reaches(t.mem, r, gpa, a));
    }
}

/// T1 holds in `t` if it holds in `s`, with the same children, whose walks translate alike.
pub proof fn lemma_t1_transfer(s: State, t: State)
    requires
        s.t1(),
        t.labels.children == s.labels.children,
        forall|r: Root| #[trigger] s.labels.children.contains(r) ==> walks_agree(s, t, r),
    ensures
        t.t1(),
{
    assert forall|r1: Root, r2: Root, a: PhysAddr|
        #![trigger t.reaches(r1, a), t.reaches(r2, a)]
        t.labels.children.contains(r1) && t.labels.children.contains(r2) && r1 != r2 implies !(
    t.reaches(r1, a) && t.reaches(r2, a)) by {
        lemma_reaches_eq(s, t, r1, a);
        lemma_reaches_eq(s, t, r2, a);
    }
}

/// A safe state stays safe with memory that agrees with its own on the tables' frames.
pub proof fn lemma_mem_transfer(s: State, t: State)
    requires
        s.safe(),
        t == (State { mem: t.mem, ..s }),
        agree_on(s.mem, t.mem, s.labels.tables),
    ensures
        t.safe(),
{
    lemma_aux(s);
    let tables = s.labels.tables;
    assert forall|r: Root| #[trigger] s.labels.roots.contains(r) implies t.root_ok(r)
        && walks_agree(s, t, r) by {
        assert(s.root_ok(r));
        match r {
            Root::Ept(eptp) => lemma_ept_root_transfer(s.mem, t.mem, s.ept_caps, tables, eptp),
            Root::Npt(ncr3) => lemma_npt_root_transfer(s.mem, t.mem, s.npt_caps, tables, ncr3),
        }
    }
    assert(s.labels.children.subset_of(s.labels.roots));
    lemma_t1_transfer(s, t);
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        let p = s.cpus[c];
        assert forall|eptp: u64| #[trigger]
            t.labels.leased.contains((Root::Ept(eptp), c)) implies tlb_ok(
            t.mem,
            t.ept_caps,
            tables,
            p.tlb,
            eptp,
        ) by {
            lemma_tlb_ok_transfer(s.mem, t.mem, s.ept_caps, tables, p.tlb, eptp);
        }
        if let Activity::SvmGuest { entered: true, controls, .. } = p.activity {
            lemma_svm_tlb_ok_transfer(s.mem, t.mem, s.npt_caps, tables, p.svm_tlb, controls.asid);
        }
        assert forall|asid: u32| #[trigger]
            t.labels.committed.contains((c, asid)) implies t.asid_ok(c, asid) by {
            lemma_svm_tlb_ok_transfer(s.mem, t.mem, s.npt_caps, tables, p.svm_tlb, asid);
        }
    }
    lemma_aux_intro(t);
}

/// A step that changes only the processors and the VMCSs keeps a safe state safe if each
/// processor ends as `State::aux` and `State::currents_ok` want it.
pub proof fn lemma_cpus_step(s: State, t: State)
    requires
        s.safe(),
        t == (State { cpus: t.cpus, vmcss: t.vmcss, ..s }),
        forall|c: CpuId|
            #![trigger t.cpu_ok(c)]
            t.cpus.contains_key(c) ==> t.cpu_ok(c) && current_ok(t, c),
    ensures
        t.safe(),
{
    lemma_aux(s);
    lemma_t1_transfer(s, t);
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies current_ok(t, c) by {
        assert(t.cpu_ok(c));
    }
    lemma_aux_intro(t);
}

/// What processor `c` caches stays as `State::aux` wants it if it only evicts mappings, and, if
/// it ends in an SVM guest that VMRUN has entered, keeps the guest's ASID's mappings within the
/// tables' frames.
pub proof fn lemma_cached_evicts(s: State, t: State, c: CpuId)
    requires
        s.aux(),
        s.cpus.contains_key(c),
        t.mem == s.mem,
        t.ept_caps == s.ept_caps,
        t.npt_caps == s.npt_caps,
        t.labels == s.labels,
        tlb_evicts(s.cpus[c].tlb, t.cpus[c].tlb),
        svm_tlb_evicts(s.cpus[c].svm_tlb, t.cpus[c].svm_tlb),
        t.cpus[c].activity matches Activity::SvmGuest { entered: true, controls, .. } ==> t.asid_ok(
            c,
            controls.asid,
        ),
    ensures
        t.cached_ok(c),
{
    lemma_aux(s);
    assert(s.cpu_ok(c));
    let (p, q) = (s.cpus[c], t.cpus[c]);
    assert forall|eptp: u64| #[trigger]
        t.labels.leased.contains((Root::Ept(eptp), c)) implies tlb_ok(
        t.mem,
        t.ept_caps,
        t.labels.tables,
        q.tlb,
        eptp,
    ) by {
        lemma_tlb_evicts_ok(s.mem, s.ept_caps, s.labels.tables, p.tlb, q.tlb, eptp);
    }
    assert forall|asid: u32| #[trigger] t.labels.committed.contains((c, asid)) implies t.asid_ok(
        c,
        asid,
    ) by {
        lemma_svm_tlb_evicts_ok(s.mem, s.npt_caps, s.labels.tables, p.svm_tlb, q.svm_tlb, asid);
    }
}

/// A step that changes only processor `c`, and VMCSs that no other processor has active, keeps a
/// safe state safe if `c` ends as `State::aux` and `State::currents_ok` want it.
pub proof fn lemma_one_cpu(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.cpus.contains_key(c),
        t == (State { cpus: t.cpus, vmcss: t.vmcss, ..s }),
        t.cpus == s.cpus.insert(c, t.cpus[c]),
        forall|v: PhysAddr| #[trigger]
            s.vmcss.contains_key(v) && s.vmcss[v].active is Some && s.vmcss[v].active != Some(c)
                ==> t.vmcss.contains_key(v) && t.vmcss[v] == s.vmcss[v],
        t.cpu_ok(c),
        current_ok(t, c),
    ensures
        t.safe(),
{
    lemma_aux(s);
    assert forall|d: CpuId| #![trigger t.cpu_ok(d)] t.cpus.contains_key(d) implies t.cpu_ok(d)
        && current_ok(t, d) by {
        if d != c {
            assert(s.cpus.contains_key(d));
            assert(s.cpu_ok(d));
            assert(current_ok(s, d));
        }
    }
    lemma_cpus_step(s, t);
}

/// A step of hv's on processor `c` that changes only `c`, and VMCSs that no other processor has
/// active, keeps a safe state safe if `c` keeps running hv, at most evicts mappings, and has a
/// current VMCS that's active on it, if any.
pub proof fn lemma_host_step(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.hosts(c),
        t == (State { cpus: t.cpus, vmcss: t.vmcss, ..s }),
        t.cpus == s.cpus.insert(c, t.cpus[c]),
        forall|v: PhysAddr| #[trigger]
            s.vmcss.contains_key(v) && s.vmcss[v].active is Some && s.vmcss[v].active != Some(c)
                ==> t.vmcss.contains_key(v) && t.vmcss[v] == s.vmcss[v],
        t.cpus[c].activity is Host,
        tlb_evicts(s.cpus[c].tlb, t.cpus[c].tlb),
        svm_tlb_evicts(s.cpus[c].svm_tlb, t.cpus[c].svm_tlb),
        current_ok(t, c),
    ensures
        t.safe(),
{
    lemma_cached_evicts(s, t, c);
    lemma_one_cpu(s, t, c);
}

} // verus!
