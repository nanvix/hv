// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The isolation theorems as an invariant of the hardware's state (`State::inv`) that holds at
//! every boundary of a VM instruction: T1, child memory isolation; T2, hv's integrity; T3, the
//! root's confinement; T4, the safety of what the processors cache for guests; T5, interrupt
//! isolation; and T10, child confinement (docs/theorem-coverage.md). Each wrapper of a VM
//! instruction requires the invariant, and that the instruction keeps it after whatever steps the
//! hardware and hv take without the token meanwhile (`State::env_then`). `machine` keeps it, with
//! the rest of `State::safe`, in an atomic invariant around the token, and proves both
//! requirements at each call.
//!
//! T1, T2, T3, and T10 speak of the tables as the hardware walks them from their roots, and of
//! whom hv keeps each frame for (`Labels`). T4 speaks of what a guest may reach through what its
//! processor caches for it as well, and T5 of the controls that a guest runs with, which keep
//! interrupts that aren't its own from reaching it, and keep it from sending interrupts but
//! through hv. Each theorem states the part of hv-spec's that the model takes in. The model
//! leaves out devices and DMA, interrupt routes, the x2APIC's registers but the ICR, the xAPIC,
//! posted interrupts and AVIC, what confines the root but the ICR's intercept, the pages that hv
//! hides, and when hv may reuse tags (T4's generations).

use vstd::prelude::*;

use self::nested::{npt_root_ok, svm_tlb_ok};
use self::walks::{ept_root_ok, tlb_ok};
use super::*;
use hv_hwspec::addr::{AccessKind, GuestPhysAddr, frame_number};
use hv_hwspec::ept::{EptResult, ept_phys_addr, ept_walk};
use hv_hwspec::svm::npt::{NptResult, npt_phys_addr, npt_walk};

pub mod nested;
pub mod proofs;
pub mod walks;

verus! {

/// Whether processor `p` runs a guest.
pub open spec fn runs_guest(p: Processor) -> bool {
    p.activity is Guest || p.activity is SvmGuest
}

/// Whether memories `m1` and `m2` agree on each word of the frames in `frames`.
pub open spec fn agree_on(m1: PhysMem, m2: PhysMem, frames: Set<FrameNumber>) -> bool {
    forall|a: PhysAddr| #[trigger] frames.contains(frame_number(a)) ==> m1(a) == m2(a)
}

/// Whether a VM exit keeps field `e` of a VMCS: the controls and the host state, but for the two
/// VM-entry fields that it may write (`exit_fields`).
pub open spec fn exit_keeps(e: u32) -> bool {
    &&& field_type(e) == 0 || field_type(e) == 3
    &&& e != FIELD_ENTRY && e != FIELD_ENTRY_INTERRUPTION
}

/// The word of the MSR bitmaps at `msr_bitmap` whose bit 48 decides whether a guest's WRMSR of the
/// x2APIC ICR exits (SDM Vol. 3C §27.6.9; `msr_access_exits`).
pub open spec fn vmx_icr_word(msr_bitmap: PhysAddr) -> PhysAddr {
    ((msr_bitmap + 0x800) as u64 + 0x100) as u64
}

/// The word of the MSR permission map at `msrpm` whose bit 33 decides whether a guest's WRMSR of
/// the x2APIC ICR exits (APM §15.11; `svm_msr_write_exits`).
pub open spec fn svm_icr_word(msrpm: PhysAddr) -> PhysAddr {
    (msrpm + 0x208) as u64
}

impl Labels {
    /// Whether the guest of root `r` may reach frame `f`: a child, only the frames that hv shares
    /// with it; another guest, as the root partition, any frame that hv doesn't keep for itself.
    pub open spec fn allowed(self, r: Root, f: FrameNumber) -> bool {
        if self.children.contains(r) {
            (self.frames)(f) == (FrameLabel::Shared { child: r })
        } else {
            !((self.frames)(f) is Hv)
        }
    }

    /// The frames that the guest of root `r` may reach (`allowed`).
    pub open spec fn lands(self, r: Root) -> ISet<FrameNumber> {
        ISet::new(|f: FrameNumber| self.allowed(r, f))
    }
}

impl State {
    /// Whether the hardware's walk of `r`'s tables from their root, in memory `mem`, translates
    /// guest physical address `gpa` to an address in the frame of `a`.
    pub open spec fn walk_reaches(
        self,
        mem: PhysMem,
        r: Root,
        gpa: GuestPhysAddr,
        a: PhysAddr,
    ) -> bool {
        match r {
            Root::Ept(eptp) => match ept_walk(mem, self.ept_caps, eptp, gpa) {
                EptResult::Translated(t) => frame_number(ept_phys_addr(t, gpa)) == frame_number(a),
                _ => false,
            },
            Root::Npt(ncr3) => match npt_walk(mem, self.npt_caps, ncr3, gpa) {
                NptResult::Translated(t) => frame_number(npt_phys_addr(t, gpa)) == frame_number(a),
                _ => false,
            },
        }
    }

    /// Whether the hardware's walk of `r`'s tables from their root translates some guest physical
    /// address to one in the frame of `a`.
    pub open spec fn reaches(self, r: Root, a: PhysAddr) -> bool {
        exists|gpa: GuestPhysAddr| #[trigger] self.walk_reaches(self.mem, r, gpa, a)
    }

    /// T1: no frame is reachable through the tables of two of hv's children.
    pub open spec fn t1(self) -> bool {
        forall|r1: Root, r2: Root, a: PhysAddr|
            #![trigger self.reaches(r1, a), self.reaches(r2, a)]
            self.labels.children.contains(r1) && self.labels.children.contains(r2) && r1 != r2
                ==> !(self.reaches(r1, a) && self.reaches(r2, a))
    }

    /// T2, hv's integrity: the tables of hv's guests reach no frame that hv keeps for itself
    /// (`Labels`), and hv keeps for itself the frames of its guests' tables and filters, of its
    /// VMCBs, and of the regions of memory that the hardware owns.
    pub open spec fn t2(self) -> bool {
        &&& forall|r: Root, a: PhysAddr|
            #![trigger self.reaches(r, a)]
            self.labels.roots.contains(r) && self.reaches(r, a) ==> !((self.labels.frames)(
                frame_number(a),
            ) is Hv)
        &&& forall|f: FrameNumber| #[trigger]
            self.labels.tables.contains(f) ==> (self.labels.frames)(f) is Hv
        &&& forall|f: FrameNumber| #[trigger]
            self.labels.filters.contains(f) ==> (self.labels.frames)(f) is Hv
        &&& forall|vmcb: PhysAddr, a: PhysAddr| #[trigger]
            self.labels.vmcbs.contains(vmcb) && vmcb <= a < vmcb + PAGE ==> ((self.labels.frames)(
                #[trigger] frame_number(a),
            ) is Hv)
        &&& forall|base: PhysAddr, a: PhysAddr| #[trigger]
            self.owned.contains_key(base) && base <= a < base + self.owned[base].size ==> ((
            self.labels.frames)(#[trigger] frame_number(a)) is Hv)
    }

    /// T3, the root's confinement, as far as the tables go: the tables of hv's guests that aren't
    /// its children, the root partition's among them, reach only frames that hv keeps for the root
    /// partition or shares with a child.
    pub open spec fn t3(self) -> bool {
        forall|r: Root, a: PhysAddr|
            #![trigger self.reaches(r, a)]
            self.labels.roots.contains(r) && !self.labels.children.contains(r) && self.reaches(r, a)
                ==> {
                ||| (self.labels.frames)(frame_number(a)) is Root
                ||| (self.labels.frames)(frame_number(a)) is Shared
            }
    }

    /// Whether processor `c` runs a guest that may access the word at `a` with an access of kind
    /// `kind`: in VMX non-root operation, through its EPT mappings, or anywhere with controls
    /// outside the EPT model; under SVM, through its nested mappings, or anywhere without nested
    /// paging.
    pub open spec fn guest_may_access(self, c: CpuId, a: PhysAddr, kind: AccessKind) -> bool {
        let p = self.cpus[c];
        match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(vmcs) => {
                    let controls = self.vmcss[vmcs].controls();
                    ||| !controls_modeled(controls)
                    ||| may_access(self.mem, self.ept_caps, p.tlb, vmx_context(controls), a, kind)
                },
                None => true,
            },
            Activity::SvmGuest { entered, controls, .. } => entered && {
                ||| !controls.nested || controls.asid == 0
                ||| svm_may_access(
                    self.mem,
                    self.npt_caps,
                    p.svm_tlb,
                    svm_context(controls),
                    a,
                    kind,
                )
            },
            _ => false,
        }
    }

    /// T4, as far as isolation goes: a guest reaches only frames that it may (`Labels::allowed`),
    /// through what its processor caches for it as well as through its tables.
    pub open spec fn t4(self) -> bool {
        forall|c: CpuId, a: PhysAddr, kind: AccessKind|
            self.cpus.contains_key(c) && #[trigger] self.guest_may_access(c, a, kind) ==> (
            self.guest_root(c) matches Some(r) && self.labels.allowed(r, frame_number(a)))
    }

    /// Whether processor `c`, if it runs a guest, runs it with controls that keep interrupts that
    /// aren't the guest's from reaching it, and keep it from sending interrupts but through hv:
    /// its writes of the x2APIC ICR exit (`guest_writes_msr`), and so do NMIs, and external
    /// interrupts if it's one of hv's children.
    pub open spec fn interrupts_ok(self, c: CpuId) -> bool {
        let p = self.cpus[c];
        &&& !self.guest_writes_msr(c, MSR_X2APIC_ICR)
        &&& match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(v) => {
                    let controls = self.vmcss[v].controls();
                    &&& controls.nmi_exiting()
                    &&& self.labels.children.contains(Root::Ept(controls.eptp))
                        ==> controls.external_interrupt_exiting()
                },
                None => false,
            },
            Activity::SvmGuest { controls, .. } => {
                &&& controls.nmi
                &&& self.labels.children.contains(Root::Npt(controls.ncr3)) ==> controls.intr
            },
            _ => true,
        }
    }

    /// T5, as far as the processors go: each guest runs as `interrupts_ok` says.
    pub open spec fn t5(self) -> bool {
        forall|c: CpuId|
            #![trigger self.interrupts_ok(c)]
            self.cpus.contains_key(c) ==> self.interrupts_ok(c)
    }

    /// T10: the tables of each of hv's children reach only frames that hv shares with it.
    pub open spec fn t10(self) -> bool {
        forall|r: Root, a: PhysAddr|
            #![trigger self.reaches(r, a)]
            self.labels.children.contains(r) && self.reaches(r, a) ==> (self.labels.frames)(
                frame_number(a),
            ) == (FrameLabel::Shared { child: r })
    }

    /// The invariant that every VM instruction keeps: the isolation theorems.
    pub open spec fn inv(self) -> bool {
        &&& self.t1()
        &&& self.t2()
        &&& self.t3()
        &&& self.t4()
        &&& self.t5()
        &&& self.t10()
    }

    /// Whether each processor's current VMCS, outside the firmware, is a VMCS that's active on it
    /// (SDM Vol. 3C §27.1).
    pub open spec fn currents_ok(self) -> bool {
        forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) && !(self.cpus[c].activity is Firmware) ==> {
                self.cpus[c].current_vmcs() matches Some(v) ==> {
                    &&& self.vmcss.contains_key(v)
                    &&& self.vmcss[v].active == Some(c)
                }
            }
    }

    /// Whether the labels are consistent: children's and leased roots are roots, a processor leases
    /// one root at most, and hv keeps the frames of its guests' tables and filters for itself.
    pub open spec fn labels_ok(self) -> bool {
        &&& self.labels.children.subset_of(self.labels.roots)
        &&& forall|r: Root, c: CpuId| #[trigger]
            self.labels.leased.contains((r, c)) ==> self.labels.roots.contains(r)
        &&& forall|r1: Root, r2: Root, c: CpuId|
            #![trigger self.labels.leased.contains((r1, c)), self.labels.leased.contains((r2, c))]
            self.labels.leased.contains((r1, c)) && self.labels.leased.contains((r2, c)) ==> r1
                == r2
        &&& forall|f: FrameNumber| #[trigger]
            self.labels.tables.contains(f) ==> (self.labels.frames)(f) is Hv
        &&& forall|f: FrameNumber| #[trigger]
            self.labels.filters.contains(f) ==> (self.labels.frames)(f) is Hv
    }

    /// Whether processor `c`, if it runs a guest, runs it on a root that it leases, with controls
    /// that the model takes in, and that keep interrupts as T5 says (`interrupts_ok`), with the
    /// bit that makes the guest's writes of the x2APIC ICR exit in a frame of the filters
    /// (`Labels`), which only hv's own steps change: under VMX, modeled controls, EPT among them;
    /// under SVM, nested paging with an ASID other than 0, and a VMCB that holds no frame of the
    /// tables or the filters, as hv's VMCBs don't, though it may stop being one of them while the
    /// state lags the guest's #VMEXIT. A processor that waits for a start-up IPI, or runs the AP
    /// trampoline, is outside VMX operation.
    pub open spec fn guest_ok(self, c: CpuId) -> bool {
        let p = self.cpus[c];
        match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(v) => {
                    let controls = self.vmcss[v].controls();
                    &&& controls_modeled(controls)
                    &&& self.labels.leased.contains((Root::Ept(controls.eptp), c))
                    &&& controls.nmi_exiting()
                    &&& self.labels.children.contains(Root::Ept(controls.eptp))
                        ==> controls.external_interrupt_exiting()
                    &&& msr_access_exits(self.mem, controls, MSR_X2APIC_ICR, true)
                    &&& controls.msr_bitmaps() ==> self.labels.filters.contains(
                        frame_number(vmx_icr_word(controls.msr_bitmap)),
                    )
                },
                None => false,
            },
            Activity::SvmGuest { vmcb, controls, .. } => {
                &&& controls.nested
                &&& controls.asid != 0
                &&& self.labels.leased.contains((Root::Npt(controls.ncr3), c))
                &&& controls.nmi
                &&& self.labels.children.contains(Root::Npt(controls.ncr3)) ==> controls.intr
                &&& svm_msr_write_exits(self.mem, controls, MSR_X2APIC_ICR)
                &&& self.labels.filters.contains(frame_number(svm_icr_word(controls.msrpm)))
                &&& forall|a: PhysAddr|
                    vmcb <= a < vmcb + PAGE ==> {
                        &&& !self.labels.tables.contains(#[trigger] frame_number(a))
                        &&& !self.labels.filters.contains(frame_number(a))
                    }
            },
            Activity::WaitForSipi | Activity::Starting { .. } => p.vmx is None,
            _ => true,
        }
    }

    /// Whether the walks from root `r` read only entries in the tables' frames, and translate only
    /// to frames that its guest may reach (`Labels::lands`), which hold none of the tables, since
    /// hv keeps those for itself (`walks::ept_root_ok`, `nested::npt_root_ok`).
    pub open spec fn root_ok(self, r: Root) -> bool {
        let lands = self.labels.lands(r);
        match r {
            Root::Ept(eptp) => ept_root_ok(
                self.mem,
                self.ept_caps,
                self.labels.tables,
                lands,
                eptp,
            ),
            Root::Npt(ncr3) => npt_root_ok(
                self.mem,
                self.npt_caps,
                self.labels.tables,
                lands,
                ncr3,
            ),
        }
    }

    /// Whether each root's walks are as `root_ok` says.
    pub open spec fn roots_ok(self) -> bool {
        forall|r: Root| #[trigger] self.labels.roots.contains(r) ==> self.root_ok(r)
    }

    /// Whether what processor `c` caches for SVM guests under ASID `asid` keeps within the tables'
    /// frames, and reaches only frames that the guest of the nested root `ncr3` may reach
    /// (`nested::svm_tlb_ok`).
    pub open spec fn asid_ok(self, c: CpuId, asid: u32, ncr3: u64) -> bool {
        svm_tlb_ok(
            self.mem,
            self.npt_caps,
            self.labels.tables,
            self.labels.lands(Root::Npt(ncr3)),
            self.cpus[c].svm_tlb,
            asid,
        )
    }

    /// Whether what processor `c` caches for guests keeps within the tables' frames, and reaches
    /// only frames that its guests may reach: what it caches under the EPTRTA of the EPT that it
    /// leases (`walks::tlb_ok`), and what it caches for SVM guests under the ASID of the SVM guest
    /// that it runs, once VMRUN has entered it, and under the ASID that hv has committed it to a
    /// VMRUN with, if any (`asid_ok`), the only ASIDs whose mappings it may use, each for the
    /// nested root that it runs with the ASID. So no guest that it runs writes the tables, which
    /// keep their walks, or reaches a frame that it may not.
    pub open spec fn cached_ok(self, c: CpuId) -> bool {
        let p = self.cpus[c];
        &&& forall|eptp: u64| #[trigger]
            self.labels.leased.contains((Root::Ept(eptp), c)) ==> tlb_ok(
                self.mem,
                self.ept_caps,
                self.labels.tables,
                self.labels.lands(Root::Ept(eptp)),
                p.tlb,
                eptp,
            )
        &&& p.activity matches Activity::SvmGuest { entered: true, controls, .. } ==> {
            &&& self.asid_ok(c, controls.asid, controls.ncr3)
            &&& forall|ncr3: u64| #[trigger]
                self.labels.committed.contains((c, controls.asid, ncr3)) ==> ncr3 == controls.ncr3
        }
        &&& forall|asid: u32, ncr3: u64| #[trigger]
            self.labels.committed.contains((c, asid, ncr3)) ==> self.asid_ok(c, asid, ncr3)
    }

    /// Whether processor `c` runs guests as `guest_ok` says, and caches as `cached_ok` does.
    pub open spec fn cpu_ok(self, c: CpuId) -> bool {
        self.guest_ok(c) && self.cached_ok(c)
    }

    /// Whether each processor is as `cpu_ok` says.
    pub open spec fn cpus_ok(self) -> bool {
        forall|c: CpuId| #![trigger self.cpu_ok(c)] self.cpus.contains_key(c) ==> self.cpu_ok(c)
    }

    /// Whether the pages of hv's VMCBs are in frames that hv keeps for itself, and hold no word of
    /// the frames of the tables or the filters.
    pub open spec fn vmcbs_ok(self) -> bool {
        forall|vmcb: PhysAddr, a: PhysAddr| #[trigger]
            self.labels.vmcbs.contains(vmcb) && vmcb <= a < vmcb + PAGE ==> {
                &&& !self.labels.tables.contains(#[trigger] frame_number(a))
                &&& !self.labels.filters.contains(frame_number(a))
                &&& (self.labels.frames)(frame_number(a)) is Hv
            }
    }

    /// Whether the regions that the hardware owns are in frames that hv keeps for itself, and hold
    /// no word of the frames of the tables or the filters.
    pub open spec fn owned_ok(self) -> bool {
        forall|base: PhysAddr, a: PhysAddr| #[trigger]
            self.owned.contains_key(base) && base <= a < base + self.owned[base].size ==> {
                &&& !self.labels.tables.contains(#[trigger] frame_number(a))
                &&& !self.labels.filters.contains(frame_number(a))
                &&& (self.labels.frames)(frame_number(a)) is Hv
            }
    }

    /// What, with `currents_ok`, keeps itself across the hardware's steps and hv's, and implies
    /// `inv` (`proofs::lemma_inv`). The proofs in `proofs` may strengthen it: only they look
    /// inside it.
    #[verifier::opaque]
    pub open spec fn aux(self) -> bool {
        &&& self.labels_ok()
        &&& self.roots_ok()
        &&& self.owned_ok()
        &&& self.vmcbs_ok()
        &&& self.cpus_ok()
    }

    /// The invariant that `machine` keeps of the hardware's state.
    pub open spec fn safe(self) -> bool {
        &&& self.inv()
        &&& self.currents_ok()
        &&& self.aux()
    }

    /// What steps of the hardware's own and hv's without the token keep of processor `c`'s from
    /// this state to `t`: once out of the firmware, it stays out, in the same VMX operation, and
    /// its current VMCS keeps its fields, or the fields that a VM exit keeps (`exit_keeps`) while
    /// it runs a guest; and a processor that runs no guest doesn't start one.
    pub open spec fn cpu_keeps(self, t: State, c: CpuId) -> bool {
        let (p, q) = (self.cpus[c], t.cpus[c]);
        &&& !runs_guest(p) ==> !runs_guest(q)
        &&& !(p.activity is Firmware) ==> {
            &&& !(q.activity is Firmware)
            &&& q.vmx == p.vmx
            &&& p.current_vmcs() matches Some(v) ==> if runs_guest(p) {
                forall|e: u32| #[trigger]
                    exit_keeps(e) ==> (t.vmcss[v].fields)(e) == (self.vmcss[v].fields)(e)
            } else {
                t.vmcss[v].fields == self.vmcss[v].fields
            }
        }
    }

    /// What steps of the hardware's own and hv's without the token keep from this state to `t`
    /// (`proofs::lemma_env_steps`).
    pub open spec fn env_keeps(self, t: State) -> bool {
        &&& t.owned == self.owned
        &&& t.labels.leased == self.labels.leased
        &&& t.labels.vmcbs == self.labels.vmcbs
        &&& t.labels.committed == self.labels.committed
        &&& t.ept_caps == self.ept_caps
        &&& t.npt_caps == self.npt_caps
        &&& t.vmcss.dom() == self.vmcss.dom()
        &&& forall|v: PhysAddr| #[trigger]
            self.vmcss.contains_key(v) ==> t.vmcss[v].active == self.vmcss[v].active
        &&& t.cpus.dom() == self.cpus.dom()
        &&& forall|c: CpuId| #[trigger] self.cpus.contains_key(c) ==> self.cpu_keeps(t, c)
    }

    /// The root of the guest that processor `c` runs, if it runs one: its current VMCS's EPT, or
    /// its VMCB's nested page table.
    pub open spec fn guest_root(self, c: CpuId) -> Option<Root> {
        match self.cpus[c].activity {
            Activity::Guest => match self.cpus[c].current_vmcs() {
                Some(v) => Some(Root::Ept(self.vmcss[v].controls().eptp)),
                None => None,
            },
            Activity::SvmGuest { controls, .. } => Some(Root::Npt(controls.ncr3)),
            _ => None,
        }
    }

    /// This state without processor `c`'s leases, but that of the root of the guest that it runs,
    /// if it runs one.
    pub open spec fn released(self, c: CpuId) -> State {
        State {
            labels: Labels {
                leased: self.labels.leased.filter(
                    |l: (Root, CpuId)|
                        l.1 != c || (self.cpus.contains_key(c) && self.guest_root(c) == Some(l.0)),
                ),
                ..self.labels
            },
            ..self
        }
    }

    /// Whether the hardware may take this state to `post` by steps of its own and hv's without the
    /// token (`environment_steps`), and then a step of `step`'s.
    pub open spec fn env_then(self, post: State, step: spec_fn(State, State) -> bool) -> bool {
        exists|mid: State| #[trigger] self.environment_steps(mid) && step(mid, post)
    }

    /// Steps of the hardware's own and hv's without the token, then VMXON on processor `c`
    /// (`vmxon`).
    pub open spec fn vmxon_after(
        self,
        post: State,
        c: CpuId,
        region: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.vmxon(p, c, region, r))
    }

    /// Steps of the hardware's own and hv's without the token, then VMXOFF on processor `c`
    /// (`vmxoff`).
    pub open spec fn vmxoff_after(self, post: State, c: CpuId, r: Result<(), VmFail>) -> bool {
        self.env_then(post, |m: State, p: State| m.vmxoff(p, c, r))
    }

    /// Steps of the hardware's own and hv's without the token, then VMCLEAR on processor `c`
    /// (`vmclear`).
    pub open spec fn vmclear_after(
        self,
        post: State,
        c: CpuId,
        v: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.vmclear(p, c, v, r))
    }

    /// Steps of the hardware's own and hv's without the token, then VMPTRLD on processor `c`
    /// (`vmptrld`).
    pub open spec fn vmptrld_after(
        self,
        post: State,
        c: CpuId,
        v: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.vmptrld(p, c, v, r))
    }

    /// Steps of the hardware's own and hv's without the token, then VMREAD on processor `c`
    /// (`vmread`).
    pub open spec fn vmread_after(self, post: State, c: CpuId, r: Result<u64, VmFail>) -> bool {
        self.env_then(post, |m: State, p: State| m.vmread(p, c, r))
    }

    /// Steps of the hardware's own and hv's without the token, then VMWRITE on processor `c`
    /// (`vmwrite`).
    pub open spec fn vmwrite_after(
        self,
        post: State,
        c: CpuId,
        field: u32,
        value: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.vmwrite(p, c, field, value, r))
    }

    /// What hv vouches for as a VM entry on processor `c` happens in this state (`vmlaunch`,
    /// `vmresume`): if the EPT that the current VMCS names is one of hv's children's, `child` is
    /// true; and if the VMCS's controls use MSR bitmaps, the word of the bitmaps whose bit makes
    /// the guest's writes of the x2APIC ICR exit holds `icr`, in a frame of the filters (`Labels`).
    pub open spec fn vmx_vouched(self, c: CpuId, child: bool, icr: u64) -> bool {
        match self.cpus[c].current_vmcs() {
            Some(v) => {
                let controls = self.vmcss[v].controls();
                &&& self.labels.children.contains(Root::Ept(controls.eptp)) ==> child
                &&& controls.msr_bitmaps() ==> {
                    &&& (self.mem)(vmx_icr_word(controls.msr_bitmap)) == icr
                    &&& self.labels.filters.contains(
                        frame_number(vmx_icr_word(controls.msr_bitmap)),
                    )
                }
            },
            None => true,
        }
    }

    /// Steps of the hardware's own and hv's without the token, then a VM entry on processor `c`
    /// (`vmlaunch`, `vmresume`), for which hv vouches as `vmx_vouched` says.
    pub open spec fn vm_entry_after(
        self,
        post: State,
        c: CpuId,
        resume: bool,
        child: bool,
        icr: u64,
        r: Result<VmxEntry, VmFail>,
    ) -> bool {
        self.env_then(
            post,
            |m: State, p: State| m.vmx_vouched(c, child, icr) && m.vm_entry(p, c, resume, r),
        )
    }

    /// Steps of the hardware's own and hv's without the token, then INVEPT on processor `c`
    /// (`invept`).
    pub open spec fn invept_after(
        self,
        post: State,
        c: CpuId,
        kind: InveptType,
        eptp: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.invept(p, c, kind, eptp, r))
    }

    /// Steps of the hardware's own and hv's without the token, then INVVPID on processor `c`
    /// (`invvpid`).
    pub open spec fn invvpid_after(
        self,
        post: State,
        c: CpuId,
        kind: InvvpidType,
        vpid: u16,
        addr: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.invvpid(p, c, kind, vpid, addr, r))
    }

    /// What hv vouches for as VMRUN reads VMCB controls `controls` in this state (`vmrun_guest`):
    /// if their nested root is one of hv's children's, `child` is true; and the word of the MSR
    /// permission map whose bit makes the guest's writes of the x2APIC ICR exit holds `icr`, in a
    /// frame of the filters (`Labels`).
    pub open spec fn svm_vouched(self, controls: SvmControls, child: bool, icr: u64) -> bool {
        &&& self.labels.children.contains(Root::Npt(controls.ncr3)) ==> child
        &&& (self.mem)(svm_icr_word(controls.msrpm)) == icr
        &&& self.labels.filters.contains(frame_number(svm_icr_word(controls.msrpm)))
    }

    /// Steps of the hardware's own and hv's without the token, then a VMRUN on processor `c` of
    /// the VMCB at `vmcb`, whose controls are then `controls`, with VM_HSAVE_PA `hsave`
    /// (`vmrun_guest`), for which hv vouches as `svm_vouched` says.
    pub open spec fn svm_entry_after(
        self,
        post: State,
        c: CpuId,
        vmcb: PhysAddr,
        host: PhysAddr,
        controls: SvmControls,
        hsave: PhysAddr,
        child: bool,
        icr: u64,
        r: SvmEntry,
    ) -> bool {
        self.env_then(
            post,
            |m: State, p: State|
                {
                    &&& svm_controls(m.mem, vmcb) == controls
                    &&& m.cpus[c].hsave_pa == hsave
                    &&& m.svm_vouched(controls, child, icr)
                    &&& m.svm_entry(p, c, vmcb, host, r)
                },
        )
    }

    /// Steps of the hardware's own and hv's without the token, then VMSAVE on processor `c`
    /// (`vmsave`).
    pub open spec fn vmsave_after(self, post: State, c: CpuId, vmcb: PhysAddr) -> bool {
        self.env_then(post, |m: State, p: State| m.vmsave(p, c, vmcb))
    }

    /// Steps of the hardware's own and hv's without the token, then CLGI on processor `c`
    /// (`clgi`).
    pub open spec fn clgi_after(self, post: State, c: CpuId) -> bool {
        self.env_then(post, |m: State, p: State| m.clgi(p, c))
    }
}

} // verus!
