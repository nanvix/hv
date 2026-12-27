// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T1, child memory isolation, as an invariant of the hardware's state (`State::inv`) that holds
//! at every boundary of a VM instruction. Each wrapper of a VM instruction requires it, and that
//! the instruction keeps it after whatever steps the hardware and hv take without the token
//! meanwhile (`State::env_then`). `machine` keeps it, with the rest of `State::safe`, in an atomic
//! invariant around the token, and proves both requirements at each call.
//!
//! T1 speaks of the tables as the hardware walks them from their roots (docs/theorem-coverage.md,
//! T1): no frame is reachable through the tables of two of hv's children. What a processor caches
//! of them is T4's; `State::safe` takes it in only as far as T1 needs it.

use vstd::prelude::*;

use self::nested::{npt_root_ok, svm_tlb_ok};
use self::walks::{ept_root_ok, tlb_ok};
use super::*;
use hv_hwspec::addr::{GuestPhysAddr, frame_number};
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

    /// The invariant that every VM instruction keeps. T1 is its only conjunct so far.
    pub open spec fn inv(self) -> bool {
        self.t1()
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

    /// Whether the labels are consistent: children's and leased roots are roots.
    pub open spec fn labels_ok(self) -> bool {
        &&& self.labels.children.subset_of(self.labels.roots)
        &&& forall|r: Root, c: CpuId| #[trigger]
            self.labels.leased.contains((r, c)) ==> self.labels.roots.contains(r)
    }

    /// Whether processor `c`, if it runs a guest, runs it on a root that it leases, with controls
    /// that the model takes in: under VMX, modeled controls, EPT among them; under SVM, nested
    /// paging with an ASID other than 0, and a VMCB that holds no frame of the tables, as hv's
    /// VMCBs don't (`Labels`), though it may stop being one of them while the state lags the
    /// guest's #VMEXIT. A processor that waits for a start-up IPI, or runs the AP trampoline, is
    /// outside VMX operation.
    pub open spec fn guest_ok(self, c: CpuId) -> bool {
        let p = self.cpus[c];
        match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(v) => {
                    let controls = self.vmcss[v].controls();
                    &&& controls_modeled(controls)
                    &&& self.labels.leased.contains((Root::Ept(controls.eptp), c))
                },
                None => false,
            },
            Activity::SvmGuest { vmcb, controls, .. } => {
                &&& controls.nested
                &&& controls.asid != 0
                &&& self.labels.leased.contains((Root::Npt(controls.ncr3), c))
                &&& forall|a: PhysAddr|
                    vmcb <= a < vmcb + PAGE ==> !self.labels.tables.contains(
                        #[trigger] frame_number(a),
                    )
            },
            Activity::WaitForSipi | Activity::Starting { .. } => p.vmx is None,
            _ => true,
        }
    }

    /// Whether the walks from root `r` read only entries in the tables' frames, and translate to
    /// no address in them (`walks::ept_root_ok`, `nested::npt_root_ok`).
    pub open spec fn root_ok(self, r: Root) -> bool {
        match r {
            Root::Ept(eptp) => ept_root_ok(self.mem, self.ept_caps, self.labels.tables, eptp),
            Root::Npt(ncr3) => npt_root_ok(self.mem, self.npt_caps, self.labels.tables, ncr3),
        }
    }

    /// Whether each root's walks keep within the tables' frames (`root_ok`).
    pub open spec fn roots_ok(self) -> bool {
        forall|r: Root| #[trigger] self.labels.roots.contains(r) ==> self.root_ok(r)
    }

    /// Whether what processor `c` caches for SVM guests under ASID `asid` keeps within the tables'
    /// frames (`nested::svm_tlb_ok`).
    pub open spec fn asid_ok(self, c: CpuId, asid: u32) -> bool {
        svm_tlb_ok(self.mem, self.npt_caps, self.labels.tables, self.cpus[c].svm_tlb, asid)
    }

    /// Whether what processor `c` caches for guests keeps within the tables' frames: what it
    /// caches under the EPTRTA of each EPT that it leases (`walks::tlb_ok`), and what it caches
    /// for SVM guests under the ASID of the SVM guest that it runs, once VMRUN has entered it, and
    /// under each ASID that hv has committed it to a VMRUN with (`asid_ok`), the only ASIDs whose
    /// mappings it may use. So no guest that it runs writes the tables, which keep their walks.
    pub open spec fn cached_ok(self, c: CpuId) -> bool {
        let p = self.cpus[c];
        &&& forall|eptp: u64| #[trigger]
            self.labels.leased.contains((Root::Ept(eptp), c)) ==> tlb_ok(
                self.mem,
                self.ept_caps,
                self.labels.tables,
                p.tlb,
                eptp,
            )
        &&& p.activity matches Activity::SvmGuest { entered: true, controls, .. } ==> self.asid_ok(
            c,
            controls.asid,
        )
        &&& forall|asid: u32| #[trigger]
            self.labels.committed.contains((c, asid)) ==> self.asid_ok(c, asid)
    }

    /// Whether processor `c` runs guests as `guest_ok` says, and caches as `cached_ok` does.
    pub open spec fn cpu_ok(self, c: CpuId) -> bool {
        self.guest_ok(c) && self.cached_ok(c)
    }

    /// Whether each processor is as `cpu_ok` says.
    pub open spec fn cpus_ok(self) -> bool {
        forall|c: CpuId| #![trigger self.cpu_ok(c)] self.cpus.contains_key(c) ==> self.cpu_ok(c)
    }

    /// Whether no page of hv's VMCBs holds a word of the tables' frames.
    pub open spec fn vmcbs_ok(self) -> bool {
        forall|vmcb: PhysAddr, a: PhysAddr| #[trigger]
            self.labels.vmcbs.contains(vmcb) && vmcb <= a < vmcb + PAGE
                ==> !self.labels.tables.contains(#[trigger] frame_number(a))
    }

    /// Whether no region that the hardware owns holds a word of the tables' frames.
    pub open spec fn owned_ok(self) -> bool {
        forall|base: PhysAddr, a: PhysAddr| #[trigger]
            self.owned.contains_key(base) && base <= a < base + self.owned[base].size
                ==> !self.labels.tables.contains(#[trigger] frame_number(a))
    }

    /// What, with `inv` and `currents_ok`, keeps `inv` across the hardware's steps and hv's. The
    /// proofs in `proofs` may strengthen it: only they look inside it.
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

    /// Steps of the hardware's own and hv's without the token, then a VM entry on processor `c`
    /// (`vmlaunch`, `vmresume`).
    pub open spec fn vm_entry_after(
        self,
        post: State,
        c: CpuId,
        resume: bool,
        r: Result<VmxEntry, VmFail>,
    ) -> bool {
        self.env_then(post, |m: State, p: State| m.vm_entry(p, c, resume, r))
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

    /// Steps of the hardware's own and hv's without the token, then a VMRUN on processor `c` of
    /// the VMCB at `vmcb`, whose controls are then `controls`, with VM_HSAVE_PA `hsave`
    /// (`vmrun_guest`).
    pub open spec fn svm_entry_after(
        self,
        post: State,
        c: CpuId,
        vmcb: PhysAddr,
        host: PhysAddr,
        controls: SvmControls,
        hsave: PhysAddr,
        r: SvmEntry,
    ) -> bool {
        self.env_then(
            post,
            |m: State, p: State|
                {
                    &&& svm_controls(m.mem, vmcb) == controls
                    &&& m.cpus[c].hsave_pa == hsave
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
