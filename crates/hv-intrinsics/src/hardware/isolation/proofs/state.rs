// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the proofs of the steps share: no guest writes a frame that hv keeps for itself, the
//! frames of the tables and the filters among them, so a step keeps those (`lemma_tables_kept`),
//! and a safe state stays safe with memory that agrees with its own on them
//! (`lemma_mem_transfer`); and a step that changes only the processors and the VMCSs keeps a safe
//! state safe if each processor ends as `State::aux` wants it (`lemma_cpus_step`), as when it
//! changes only one processor (`lemma_one_cpu`).

use vstd::prelude::*;

use super::super::super::*;
use super::super::nested::{
    lemma_npt_root_transfer, lemma_npt_walk_may_write_keeps, lemma_svm_may_access_in,
    lemma_svm_tlb_evicts_ok, lemma_svm_tlb_ok_transfer, svm_tlb_ok,
};
use super::super::walks::{
    lemma_ept_root_transfer, lemma_may_access_in, lemma_tlb_evicts_ok, lemma_tlb_ok_transfer,
    tlb_ok,
};
use super::super::*;
use super::theorems::{lemma_allowed_not_hv, lemma_inv, lemma_svm_icr, lemma_vmx_icr};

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

/// Whether what processor `c` caches under the ASID of the SVM guest that it runs, once VMRUN has
/// entered it, is as `State::cached_ok` wants it.
pub open spec fn entered_ok(s: State, c: CpuId) -> bool {
    s.cpus[c].activity matches Activity::SvmGuest { entered: true, controls, .. } ==> {
        &&& s.asid_ok(c, controls.asid, controls.ncr3)
        &&& forall|ncr3: u64| #[trigger]
            s.labels.committed.contains((c, controls.asid, ncr3)) ==> ncr3 == controls.ncr3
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

/// `State::aux` from its conjuncts, which imply the isolation theorems too.
pub proof fn lemma_aux_intro(s: State)
    requires
        s.labels_ok(),
        s.roots_ok(),
        s.owned_ok(),
        s.vmcbs_ok(),
        s.cpus_ok(),
    ensures
        s.aux(),
        s.inv(),
{
    reveal(State::aux);
    lemma_inv(s);
}

/// What a processor caches after INIT keeps within any frames.
pub proof fn lemma_no_mappings_ok(
    mem: PhysMem,
    ept_caps: EptCaps,
    npt_caps: NptCaps,
    tables: Set<FrameNumber>,
)
    ensures
        forall|lands: ISet<FrameNumber>, eptp: u64| #[trigger]
            tlb_ok(mem, ept_caps, tables, lands, no_mappings(), eptp),
        forall|lands: ISet<FrameNumber>, asid: u32| #[trigger]
            svm_tlb_ok(mem, npt_caps, tables, lands, no_svm_mappings(), asid),
{
    reveal(tlb_ok);
    reveal(svm_tlb_ok);
}

/// A root that a processor leases keeps its walks within the tables' frames and those that its
/// guest may reach.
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

/// A guest's write reaches no word of a frame that hv keeps for itself, but for a nested walk's
/// update of the accessed and dirty flags of the tables' entries, which leaves the word as it is.
pub proof fn lemma_guest_write_keeps(s: State, c: CpuId, a: PhysAddr, v: u64)
    requires
        s.aux(),
        s.cpus.contains_key(c),
        s.guest_writes(c, a, v),
        (s.labels.frames)(frame_number(a)) is Hv,
    ensures
        v == (s.mem)(a),
{
    lemma_aux(s);
    let p = s.cpus[c];
    assert(s.cpu_ok(c));
    match p.activity {
        Activity::Guest => {
            let controls = s.vmcss[p.current_vmcs()->Some_0].controls();
            let r = Root::Ept(controls.eptp);
            lemma_leased_root(s, r, c);
            lemma_may_access_in(
                s.mem,
                s.ept_caps,
                s.labels.tables,
                s.labels.lands(r),
                p.tlb,
                vmx_context(controls),
                a,
                AccessKind::Write,
            );
            lemma_allowed_not_hv(s.labels, r, frame_number(a));
        },
        Activity::SvmGuest { controls, .. } => {
            let ctx = svm_context(controls);
            let r = Root::Npt(controls.ncr3);
            lemma_leased_root(s, r, c);
            if svm_may_access(s.mem, s.npt_caps, p.svm_tlb, ctx, a, AccessKind::Write) {
                lemma_svm_may_access_in(
                    s.mem,
                    s.npt_caps,
                    s.labels.tables,
                    s.labels.lands(r),
                    p.svm_tlb,
                    ctx,
                    a,
                    AccessKind::Write,
                );
                lemma_allowed_not_hv(s.labels, r, frame_number(a));
            } else {
                lemma_npt_walk_may_write_keeps(
                    s.mem,
                    s.npt_caps,
                    s.labels.tables,
                    s.labels.lands(r),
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

/// A step that changes memory as `State::mem_changes` says, with `extra` outside the frames of the
/// tables and the filters, keeps those frames.
pub proof fn lemma_tables_kept(s: State, t: State, extra: spec_fn(PhysAddr) -> bool)
    requires
        s.aux(),
        s.mem_changes(t, extra),
        forall|a: PhysAddr| #[trigger]
            extra(a) ==> !s.labels.tables.contains(frame_number(a)) && !s.labels.filters.contains(
                frame_number(a),
            ),
    ensures
        agree_on(s.mem, t.mem, s.labels.tables),
        agree_on(s.mem, t.mem, s.labels.filters),
{
    lemma_aux(s);
    assert forall|a: PhysAddr|
        s.labels.tables.contains(frame_number(a)) || s.labels.filters.contains(
            frame_number(a),
        ) implies #[trigger] (s.mem)(a) == (t.mem)(a) by {
        if (t.mem)(a) != (s.mem)(a) {
            assert(extra(a) || s.may_change(t, a));
            let c = choose|c: CpuId| #[trigger]
                s.cpus.contains_key(c) && s.guest_writes(c, a, (t.mem)(a));
            lemma_guest_write_keeps(s, c, a, (t.mem)(a));
        }
    }
}

/// A safe state stays safe with memory that agrees with its own on the frames of the tables and
/// the filters.
pub proof fn lemma_mem_transfer(s: State, t: State)
    requires
        s.safe(),
        t == (State { mem: t.mem, ..s }),
        agree_on(s.mem, t.mem, s.labels.tables),
        agree_on(s.mem, t.mem, s.labels.filters),
    ensures
        t.safe(),
{
    lemma_aux(s);
    let tables = s.labels.tables;
    assert forall|r: Root| #[trigger] t.labels.roots.contains(r) implies t.root_ok(r) by {
        assert(s.root_ok(r));
        let lands = s.labels.lands(r);
        match r {
            Root::Ept(eptp) => lemma_ept_root_transfer(
                s.mem,
                t.mem,
                s.ept_caps,
                tables,
                lands,
                eptp,
            ),
            Root::Npt(ncr3) => lemma_npt_root_transfer(
                s.mem,
                t.mem,
                s.npt_caps,
                tables,
                lands,
                ncr3,
            ),
        }
    }
    assert forall|c: CpuId| #![trigger t.cpu_ok(c)] t.cpus.contains_key(c) implies t.cpu_ok(c) by {
        assert(s.cpu_ok(c));
        let p = s.cpus[c];
        match p.activity {
            Activity::Guest => {
                if let Some(v) = p.current_vmcs() {
                    let controls = s.vmcss[v].controls();
                    lemma_vmx_icr(s.mem, controls);
                    lemma_vmx_icr(t.mem, controls);
                    if controls.msr_bitmaps() {
                        assert(s.labels.filters.contains(
                            frame_number(vmx_icr_word(controls.msr_bitmap)),
                        ));
                    }
                }
            },
            Activity::SvmGuest { controls, .. } => {
                lemma_svm_icr(s.mem, controls);
                lemma_svm_icr(t.mem, controls);
                assert(s.labels.filters.contains(frame_number(svm_icr_word(controls.msrpm))));
            },
            _ => {},
        }
        assert(t.guest_ok(c));
        assert forall|eptp: u64| #[trigger]
            t.labels.leased.contains((Root::Ept(eptp), c)) implies tlb_ok(
            t.mem,
            t.ept_caps,
            tables,
            t.labels.lands(Root::Ept(eptp)),
            p.tlb,
            eptp,
        ) by {
            lemma_tlb_ok_transfer(
                s.mem,
                t.mem,
                s.ept_caps,
                tables,
                s.labels.lands(Root::Ept(eptp)),
                p.tlb,
                eptp,
            );
        }
        if let Activity::SvmGuest { entered: true, controls, .. } = p.activity {
            lemma_svm_tlb_ok_transfer(
                s.mem,
                t.mem,
                s.npt_caps,
                tables,
                s.labels.lands(Root::Npt(controls.ncr3)),
                p.svm_tlb,
                controls.asid,
            );
        }
        assert forall|asid: u32, ncr3: u64| #[trigger]
            t.labels.committed.contains((c, asid, ncr3)) implies t.asid_ok(c, asid, ncr3) by {
            lemma_svm_tlb_ok_transfer(
                s.mem,
                t.mem,
                s.npt_caps,
                tables,
                s.labels.lands(Root::Npt(ncr3)),
                p.svm_tlb,
                asid,
            );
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
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies current_ok(t, c) by {
        assert(t.cpu_ok(c));
    }
    lemma_aux_intro(t);
}

/// What processor `c` caches stays as `State::aux` wants it if it only evicts mappings, and it
/// either keeps running what it ran, or caches for the SVM guest that it ends in, if VMRUN has
/// entered it, as `entered_ok` says.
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
        t.cpus[c].activity == s.cpus[c].activity || entered_ok(t, c),
    ensures
        t.cached_ok(c),
{
    lemma_aux(s);
    assert(s.cpu_ok(c));
    let (p, q) = (s.cpus[c], t.cpus[c]);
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
        lemma_tlb_evicts_ok(
            s.mem,
            s.ept_caps,
            tables,
            s.labels.lands(Root::Ept(eptp)),
            p.tlb,
            q.tlb,
            eptp,
        );
    }
    if q.activity == p.activity {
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
    }
    assert(entered_ok(t, c));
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
