// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The isolation theorems from what `State::aux` holds (`lemma_inv`): a root's walks translate
//! only to frames that its guest may reach (`lemma_reaches_allowed`), and so does what a processor
//! caches for the guest that it runs (`lemma_access_allowed`), which runs with the controls that
//! T5 wants.

use vstd::prelude::*;

use super::super::super::*;
use super::super::nested::{lemma_svm_may_access_in, npt_root_ok, npt_walk_ok};
use super::super::walks::{ept_root_ok, ept_walk_ok, lemma_may_access_in};
use super::super::*;
use hv_hwspec::addr::Perms;
use hv_hwspec::ept::ept_levels;
use hv_hwspec::svm::npt::npt_levels;

verus! {

/// Labels with the same children and the same owners of frames let each root reach the same
/// frames.
pub proof fn lemma_lands_eq(l1: Labels, l2: Labels)
    requires
        l1.children == l2.children,
        l1.frames == l2.frames,
    ensures
        forall|r: Root| #[trigger] l1.lands(r) == l2.lands(r),
{
    assert forall|r: Root| #[trigger] l1.lands(r) == l2.lands(r) by {
        assert(l1.lands(r) =~= l2.lands(r));
    }
}

/// A root whose walks are as `State::root_ok` says translates only to frames that its guest may
/// reach.
pub proof fn lemma_reaches_allowed(s: State, r: Root, a: PhysAddr)
    requires
        s.root_ok(r),
        s.reaches(r, a),
    ensures
        s.labels.allowed(r, frame_number(a)),
{
    let gpa = choose|gpa: GuestPhysAddr| #[trigger] s.walk_reaches(s.mem, r, gpa, a);
    let lands = s.labels.lands(r);
    match r {
        Root::Ept(eptp) => {
            reveal(ept_root_ok);
            assert(ept_walk_ok(
                s.mem,
                s.ept_caps,
                s.labels.tables,
                lands,
                gpa,
                ept_levels(eptp),
                eptp,
                Perms::all(),
            ));
        },
        Root::Npt(ncr3) => {
            reveal(npt_root_ok);
            assert(npt_walk_ok(
                s.mem,
                s.npt_caps,
                s.labels.tables,
                lands,
                gpa,
                npt_levels(s.npt_caps),
                ncr3,
                Perms::all(),
            ));
        },
    }
    assert(lands.contains(frame_number(a)));
}

/// A frame that a guest may reach is one that hv doesn't keep for itself.
pub proof fn lemma_allowed_not_hv(l: Labels, r: Root, f: FrameNumber)
    requires
        l.allowed(r, f),
    ensures
        !((l.frames)(f) is Hv),
{
}

/// A guest that processor `c` runs reaches, through what `c` caches for it as well as through its
/// tables, only frames that it may.
pub proof fn lemma_access_allowed(s: State, c: CpuId, a: PhysAddr, kind: AccessKind)
    requires
        s.labels_ok(),
        s.roots_ok(),
        s.cpu_ok(c),
        s.guest_may_access(c, a, kind),
    ensures
        s.guest_root(c) matches Some(r) && s.labels.allowed(r, frame_number(a)),
{
    let p = s.cpus[c];
    match p.activity {
        Activity::Guest => {
            let controls = s.vmcss[p.current_vmcs()->Some_0].controls();
            let r = Root::Ept(controls.eptp);
            assert(s.labels.leased.contains((r, c)));
            assert(s.labels.roots.contains(r));
            assert(s.root_ok(r));
            lemma_may_access_in(
                s.mem,
                s.ept_caps,
                s.labels.tables,
                s.labels.lands(r),
                p.tlb,
                vmx_context(controls),
                a,
                kind,
            );
        },
        Activity::SvmGuest { controls, .. } => {
            let r = Root::Npt(controls.ncr3);
            assert(s.labels.leased.contains((r, c)));
            assert(s.labels.roots.contains(r));
            assert(s.root_ok(r));
            lemma_svm_may_access_in(
                s.mem,
                s.npt_caps,
                s.labels.tables,
                s.labels.lands(r),
                p.svm_tlb,
                svm_context(controls),
                a,
                kind,
            );
        },
        _ => {},
    }
}

/// A processor that runs as `State::guest_ok` says runs its guest as T5 wants.
pub proof fn lemma_interrupts_ok(s: State, c: CpuId)
    requires
        s.guest_ok(c),
    ensures
        s.interrupts_ok(c),
{
    let p = s.cpus[c];
    match p.activity {
        Activity::Guest => {},
        Activity::SvmGuest { .. } => {},
        _ => {},
    }
}

/// Whether a VMX guest's WRMSR of the x2APIC ICR exits depends, in memory, only on bit 48 of the
/// word at `vmx_icr_word`.
pub proof fn lemma_vmx_icr(mem: PhysMem, c: VmcsControls)
    ensures
        msr_access_exits(mem, c, MSR_X2APIC_ICR, true) == (!c.msr_bitmaps() || bit(
            mem(vmx_icr_word(c.msr_bitmap)),
            48,
        )),
{
    assert((0x830u32 & 0x1fff) as u64 == 0x830u64) by (bit_vector);
    assert(0x830u64 / 64 * 8 == 0x100u64);
    assert(0x830u64 % 64 == 48u64);
}

/// Whether an SVM guest's WRMSR of the x2APIC ICR exits depends, in memory, only on bit 33 of the
/// word at `svm_icr_word`.
pub proof fn lemma_svm_icr(mem: PhysMem, c: SvmControls)
    ensures
        svm_msr_write_exits(mem, c, MSR_X2APIC_ICR) == (c.msr_prot && bit(
            mem(svm_icr_word(c.msrpm)),
            33,
        )),
{
    assert(msrpm_range(MSR_X2APIC_ICR) == Some(0u64));
    assert(msrpm_bit(0, MSR_X2APIC_ICR, true) == 4193u64);
    assert(4193u64 / 64 * 8 == 0x208u64);
    assert(4193u64 % 64 == 33u64);
}

/// `State::aux`'s conjuncts imply the isolation theorems.
pub proof fn lemma_inv(s: State)
    requires
        s.labels_ok(),
        s.roots_ok(),
        s.owned_ok(),
        s.vmcbs_ok(),
        s.cpus_ok(),
    ensures
        s.inv(),
{
    let labels = s.labels;
    assert(labels.children.subset_of(labels.roots));
    assert forall|r: Root, a: PhysAddr|
        #![trigger s.reaches(r, a)]
        labels.roots.contains(r) && s.reaches(r, a) implies labels.allowed(r, frame_number(a)) by {
        lemma_reaches_allowed(s, r, a);
    }
    assert forall|r: Root, a: PhysAddr|
        #![trigger s.reaches(r, a)]
        labels.children.contains(r) && s.reaches(r, a) implies (labels.frames)(frame_number(a)) == (
    FrameLabel::Shared { child: r }) by {
        assert(labels.roots.contains(r));
    }
    assert(s.t10());
    assert forall|r1: Root, r2: Root, a: PhysAddr|
        #![trigger s.reaches(r1, a), s.reaches(r2, a)]
        labels.children.contains(r1) && labels.children.contains(r2) && r1 != r2 implies !(
    s.reaches(r1, a) && s.reaches(r2, a)) by {
        if s.reaches(r1, a) && s.reaches(r2, a) {
            assert((labels.frames)(frame_number(a)) == (FrameLabel::Shared { child: r1 }));
            assert((labels.frames)(frame_number(a)) == (FrameLabel::Shared { child: r2 }));
        }
    }
    assert(s.t1());
    assert forall|r: Root, a: PhysAddr|
        #![trigger s.reaches(r, a)]
        labels.roots.contains(r) && s.reaches(r, a) implies !((labels.frames)(
        frame_number(a),
    ) is Hv) by {
        lemma_allowed_not_hv(labels, r, frame_number(a));
    }
    assert(s.t2());
    assert(s.t3());
    assert forall|c: CpuId, a: PhysAddr, kind: AccessKind|
        s.cpus.contains_key(c) && #[trigger] s.guest_may_access(c, a, kind) implies (s.guest_root(
        c,
    ) matches Some(r) && labels.allowed(r, frame_number(a))) by {
        assert(s.cpu_ok(c));
        lemma_access_allowed(s, c, a, kind);
    }
    assert(s.t4());
    assert forall|c: CpuId|
        #![trigger s.interrupts_ok(c)]
        s.cpus.contains_key(c) implies s.interrupts_ok(c) by {
        assert(s.cpu_ok(c));
        lemma_interrupts_ok(s, c);
    }
    assert(s.t5());
}

} // verus!
