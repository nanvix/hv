// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's hold on the hardware: the token ([`Hardware`]) in an atomic invariant that keeps
//! `State::safe`, and so the isolation theorems that `State::inv` names, at every boundary of a
//! VM instruction, and the ghost fragments that tell each processor what it may count on between
//! its instructions.
//!
//! [`start`] boots the hardware and makes the invariant. It returns the bootstrap processor's
//! [`Core`] and the other processors' ([`Aps`]). A processor executes the VM instructions that
//! change what it counts on through its `Core`, whose methods open the invariant around the
//! instruction's wrapper, prove that `State::inv` holds and that the instruction keeps it, and
//! keep the fields that the processor wrote to its current VMCS since it loaded it
//! (`Core::written`). A [`Handle`] reaches the invariant without a `Core`: for the instructions
//! that change nothing that a processor counts on, for giving the hardware memory and taking it
//! back, and for claiming VMCBs and ending the claims.
//!
//! The hardware owns the regions that hv gives it ([`Handle::give`]), and each one's [`Receipt`]
//! says so, and where it may be active as a VMCS; hv takes back a VMCS's region that's active
//! nowhere with the receipt ([`Handle::reclaim`]). A [`Claim`] says that a page is one of hv's
//! VMCBs (`Labels`), which hv keeps writing, and an SVM guest may run on, until hv ends it
//! ([`Handle::unclaim`]).

use core::sync::atomic::AtomicU32;

use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;
use vstd::resource::Loc;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};

use hv_hwspec::addr::PhysAddr;

#[cfg(verus_only)]
use super::isolation::{exit_keeps, runs_guest};
use super::{CpuId, Hardware, Purpose, Region, SvmControls};
#[cfg(verus_only)]
use super::{
    FIELD_ENTRY, FIELD_ENTRY_MSR_LOAD_COUNT, FIELD_EPTP, FIELD_EXIT, FIELD_EXIT_MSR_LOAD_COUNT,
    FIELD_EXIT_MSR_STORE_COUNT, FIELD_HOST_RSP, FIELD_INSTRUCTION_ERROR, FIELD_PIN, FIELD_PROC,
    FIELD_PROC2, PAGE, PHYS_END, Root, State, controls_of, field_mask, physical,
};
use crate::svm::{Entry as SvmEntry, Gprs as SvmGprs, Kick, Switch as SvmSwitch};
use crate::vmx::{
    Entry as VmxEntry, Gprs as VmxGprs, InveptType, InvvpidType, Switch as VmxSwitch, VmFail,
};
#[cfg(verus_only)]
use crate::vmx::{gave, invept_ran, invvpid_ran, wrote};
#[cfg(verus_only)]
use hv_hwspec::addr::frame_number;
#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled};
#[cfg(verus_only)]
use vstd::set_lib::set_int_range;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The namespace of the machine's invariant.
pub open spec const MACHINE_NS: int = 2;

/// The locations of the ghost maps that the machine's invariant keeps: the fields that each
/// processor wrote to its current VMCS, the regions that hv gave the hardware, and hv's VMCBs.
pub ghost struct Ids {
    pub cpus: Loc,
    pub regions: Loc,
    pub claims: Loc,
}

/// The locations of the ghost maps that `start` made.
pub uninterp spec fn ids() -> Ids;

/// Fixes `ids()` as the locations of the ghost maps that `start` makes.
///
/// Trusted: only `start` calls it, and hv calls `start` once (docs/TRUSTED.md, "The machine").
#[verifier::external_body]
proof fn fix_ids(k: Ids)
    ensures
        ids() == k,
{
}

/// A region that hv gave the hardware: the region, and the processor on which it may be active
/// as a VMCS, if any.
pub ghost struct Owned {
    pub region: Region,
    pub active: Option<CpuId>,
}

/// Whether VMCS field `f` keeps what hv writes to it: all but the VM-instruction error field,
/// which a failing VMX instruction writes, and the host RSP field, which each VM entry writes.
pub open spec fn tracked_field(f: u32) -> bool {
    f != FIELD_INSTRUCTION_ERROR && f != FIELD_HOST_RSP
}

/// Whether processor `c`'s current VMCS holds `value` in field `f` in `s`, and keeps holding it
/// until hv writes the field again: `f` keeps what hv writes to it, the processor is out of the
/// firmware, with a current VMCS, and it runs no guest whose VM exit may write `f`.
pub open spec fn field_ok(s: State, c: CpuId, f: u32, value: u64) -> bool {
    let p = s.cpus[c];
    &&& tracked_field(f)
    &&& !(p.activity is Firmware)
    &&& runs_guest(p) ==> exit_keeps(f)
    &&& match p.current_vmcs() {
        Some(v) => s.vmcss.contains_key(v) && (s.vmcss[v].fields)(f) == value,
        None => false,
    }
}

/// Whether processor `c`'s current VMCS holds each field in `w` that hv wrote to it (`field_ok`).
pub open spec fn written_ok(s: State, c: CpuId, w: Map<u32, u64>) -> bool {
    forall|f: u32| #[trigger] w.contains_key(f) ==> field_ok(s, c, f, w[f])
}

/// The fields `w` after a VMWRITE of `value` to `field`, which takes the bits of `value` that
/// the field holds, or leaves a 64-bit field unknown after a write to its high half.
pub open spec fn written_after(w: Map<u32, u64>, field: u32, value: u64) -> Map<u32, u64> {
    if field & 1 == 0 {
        if tracked_field(field) {
            w.insert(field, value & field_mask(field))
        } else {
            w.remove(field)
        }
    } else {
        w.remove(field).remove(field & !1u32)
    }
}

/// The fields `w` after a VM entry with outcome `r`: those that the VM exit that ends the guest's
/// run keeps (`exit_keeps`), if the guest ran, and all of them otherwise.
pub open spec fn entered(w: Map<u32, u64>, r: Result<VmxEntry, VmFail>) -> Map<u32, u64> {
    match r {
        Ok(VmxEntry::Exited) => w.filter_keys(|f: u32| exit_keeps(f)),
        _ => w,
    }
}

/// The controls in fields `w`.
pub open spec fn written_controls(w: Map<u32, u64>) -> VmcsControls {
    controls_of(|f: u32| w[f])
}

/// Whether fields `w` hold each control that `controls_modeled` reads, and the controls are
/// within the model, so that a VM entry with them keeps `State::safe`.
pub open spec fn entry_ready(w: Map<u32, u64>) -> bool {
    &&& w.contains_key(FIELD_PIN) && w.contains_key(FIELD_PROC) && w.contains_key(FIELD_PROC2)
    &&& w.contains_key(FIELD_EXIT) && w.contains_key(FIELD_ENTRY) && w.contains_key(FIELD_EPTP)
    &&& w.contains_key(FIELD_EXIT_MSR_STORE_COUNT) && w.contains_key(FIELD_EXIT_MSR_LOAD_COUNT)
    &&& w.contains_key(FIELD_ENTRY_MSR_LOAD_COUNT)
    &&& controls_modeled(written_controls(w))
}

/// Whether the controls in fields `w` make a VMX guest's NMIs exit, and its physical interrupts
/// too if it's one of hv's children (`child`), and, with MSR bitmaps whose word for the guest's
/// writes of the x2APIC ICR holds `icr`, make those writes exit, as T5 wants.
pub open spec fn interrupts_ready(w: Map<u32, u64>, child: bool, icr: u64) -> bool {
    let controls = written_controls(w);
    &&& controls.nmi_exiting()
    &&& child ==> controls.external_interrupt_exiting()
    &&& controls.msr_bitmaps() ==> bit(icr, 48)
}

/// Whether SVM controls `controls` make the guest's NMIs exit, and its physical interrupts too if
/// it's one of hv's children (`child`), and, with an MSR permission map whose word for the guest's
/// writes of the x2APIC ICR holds `icr`, make those writes exit, as T5 wants.
pub open spec fn svm_interrupts_ready(controls: SvmControls, child: bool, icr: u64) -> bool {
    &&& controls.nmi
    &&& child ==> controls.intr
    &&& controls.msr_prot
    &&& bit(icr, 33)
}

/// Whether each processor's current VMCS holds the fields in `ws` that hv wrote to it
/// (`written_ok`).
pub open spec fn writtens_ok(s: State, ws: Map<CpuId, Map<u32, u64>>) -> bool {
    forall|c: CpuId| #[trigger]
        ws.contains_key(c) ==> s.cpus.contains_key(c) && written_ok(s, c, ws[c])
}

/// Whether the hardware owns each region in `rs`, and each VMCS that's active on a processor is
/// one of them, which says so.
pub open spec fn regions_ok(s: State, rs: Map<PhysAddr, Owned>) -> bool {
    &&& forall|b: PhysAddr| #[trigger]
        rs.contains_key(b) ==> s.owned.contains_key(b) && s.owned[b] == rs[b].region
    &&& forall|v: PhysAddr| #[trigger]
        s.vmcss.contains_key(v) && s.vmcss[v].active is Some ==> rs.contains_key(v) && rs[v].active
            == s.vmcss[v].active
}

/// Whether each page in `cs` is one of hv's VMCBs.
pub open spec fn claims_ok(s: State, cs: Map<PhysAddr, ()>) -> bool {
    forall|b: PhysAddr| #[trigger] cs.contains_key(b) ==> s.labels.vmcbs.contains(b)
}

/// What the machine's invariant keeps of the hardware's state `s`, with its ghost maps' contents:
/// the fields that each processor wrote (`ws`), the regions that hv gave the hardware (`rs`), and
/// hv's VMCBs (`cs`).
pub open spec fn holds(
    s: State,
    ws: Map<CpuId, Map<u32, u64>>,
    rs: Map<PhysAddr, Owned>,
    cs: Map<PhysAddr, ()>,
) -> bool {
    &&& s.safe()
    &&& writtens_ok(s, ws)
    &&& regions_ok(s, rs)
    &&& claims_ok(s, cs)
}

/// The token, with the authorities over the ghost maps.
pub tracked struct Machine {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    tracked hw: Hardware,
    #[allow(dead_code)]
    tracked cpus: GhostMapAuth<CpuId, Map<u32, u64>>,
    #[allow(dead_code)]
    tracked regions: GhostMapAuth<PhysAddr, Owned>,
    #[allow(dead_code)]
    tracked claims: GhostMapAuth<PhysAddr, ()>,
}

impl Machine {
    /// The machine's invariant, with its ghost maps at `k`.
    pub closed spec fn ok(self, k: Ids) -> bool {
        &&& self.hw.wf()
        &&& self.cpus.id() == k.cpus
        &&& self.regions.id() == k.regions
        &&& self.claims.id() == k.claims
        &&& holds(self.hw@, self.cpus@, self.regions@, self.claims@)
    }

    /// Catches the token up with the hardware (`Hardware::sync`).
    proof fn sync(tracked &mut self)
        requires
            old(self).ok(ids()),
        ensures
            final(self).ok(ids()),
            old(self).hw@.env_keeps(final(self).hw@),
            final(self).cpus == old(self).cpus,
            final(self).regions == old(self).regions,
            final(self).claims == old(self).claims,
    {
        let ghost s = self.hw@;
        self.hw.sync();
        proofs::lemma_env_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
    }

    /// Catches the token up with the hardware on processor `c`, which runs hv as it takes this
    /// step (`Hardware::sync_on`).
    proof fn sync_on(tracked &mut self, c: CpuId)
        requires
            old(self).ok(ids()),
        ensures
            final(self).ok(ids()),
            old(self).hw@.env_keeps(final(self).hw@),
            final(self).hw@.hosts(c),
            final(self).cpus == old(self).cpus,
            final(self).regions == old(self).regions,
            final(self).claims == old(self).claims,
    {
        let ghost s = self.hw@;
        self.hw.sync_on(c);
        proofs::lemma_env_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
    }

    /// Ends the leases of processor `c`, which runs hv, and leases it root `r`, for the guest that
    /// it's about to enter.
    proof fn lease(tracked &mut self, r: Root, c: CpuId)
        requires
            old(self).ok(ids()),
        ensures
            final(self).ok(ids()),
            final(self).hw@.labels.leased.contains((r, c)),
            final(self).cpus == old(self).cpus,
            final(self).regions == old(self).regions,
            final(self).claims == old(self).claims,
    {
        self.sync_on(c);
        let ghost s = self.hw@;
        self.hw.release(c);
        proofs::lemma_relabel_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
        assert(s.guest_root(c) is None);
        let ghost s = self.hw@;
        self.hw.lease(r, c);
        proofs::lemma_relabel_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
    }

    /// Commits processor `c`, which runs hv, to a VMRUN on nested root `ncr3` with ASID `asid` that
    /// flushes nothing, in place of any commitment that it had, as what it caches under `asid`
    /// reaches only frames that the guest of `ncr3` may reach (`Hardware::stands`,
    /// `Hardware::commit`).
    proof fn commit(tracked &mut self, c: CpuId, asid: u32, ncr3: u64)
        requires
            old(self).ok(ids()),
        ensures
            final(self).ok(ids()),
            final(self).hw@.labels.committed.contains((c, asid, ncr3)),
            forall|n: u64| #[trigger]
                final(self).hw@.labels.committed.contains((c, asid, n)) ==> n == ncr3,
            final(self).hw@.labels.leased == old(self).hw@.labels.leased,
            final(self).cpus == old(self).cpus,
            final(self).regions == old(self).regions,
            final(self).claims == old(self).claims,
    {
        self.sync_on(c);
        let ghost s = self.hw@;
        self.hw.stands(c, asid, ncr3);
        self.hw.commit(c, asid, ncr3);
        proofs::lemma_relabel_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
    }

    /// Ends processor `c`'s commitment to a VMRUN that flushes nothing, if it has one
    /// (`Hardware::uncommit`).
    proof fn uncommit(tracked &mut self, c: CpuId)
        requires
            old(self).ok(ids()),
        ensures
            final(self).ok(ids()),
            forall|asid: u32, n: u64|
                !#[trigger] final(self).hw@.labels.committed.contains((c, asid, n)),
            final(self).hw@.labels.leased == old(self).hw@.labels.leased,
            final(self).cpus == old(self).cpus,
            final(self).regions == old(self).regions,
            final(self).claims == old(self).claims,
    {
        let ghost s = self.hw@;
        self.hw.uncommit(c);
        proofs::lemma_relabel_holds(s, self.hw@, self.cpus@, self.regions@, self.claims@);
    }
}

/// The predicate of the machine's invariant.
pub struct MachinePred;

impl InvariantPredicate<Ids, Machine> for MachinePred {
    open spec fn inv(k: Ids, m: Machine) -> bool {
        m.ok(k)
    }
}

/// The machine's invariant.
pub type MachineInv = AtomicInvariant<Ids, Machine, MachinePred>;

/// Whether `inv` is the machine's invariant.
pub open spec fn is_machine(inv: &'static MachineInv) -> bool {
    inv.constant() == ids() && inv.namespace() == MACHINE_NS
}

/// A reach of the machine's invariant, which any processor may copy and use.
pub struct Handle {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    inv: Tracked<&'static MachineInv>,
}

impl Clone for Handle {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl Copy for Handle {

}

impl Handle {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        is_machine(self.inv@)
    }

    /// Reads the field with encoding `field` of processor `c`'s current VMCS (`hardware::vmread`).
    ///
    /// Trusted: `c` is this processor (docs/TRUSTED.md, "The machine").
    pub fn vmread(&self, field: u32, Ghost(c): Ghost<CpuId>) -> (r: Result<u64, VmFail>)
        ensures
            r matches Ok(value) ==> gave(field, value),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: Result<u64, VmFail>|
                    #[trigger] s.vmread_after(post, c, r) implies post.inv() by {
                    proofs::lemma_vmread_after(s, post, c, r, ws, rs, cs);
                }
            }
            r = super::vmread(field, Tracked(&mut m.hw), Ghost(c));
            proof {
                proofs::lemma_vmread_after(s, m.hw@, c, r, ws, rs, cs);
            }
        });
        r
    }

    /// Invalidates the translations derived from EPT that `kind` names, on processor `c`
    /// (`hardware::invept`).
    ///
    /// Trusted: `c` is this processor (docs/TRUSTED.md, "The machine"). hv's NMI handler calls it
    /// even where the code that it interrupts holds the invariant open, which that section argues
    /// is sound.
    pub fn invept(&self, kind: InveptType, eptp: u64, Ghost(c): Ghost<CpuId>) -> (r: Result<
        (),
        VmFail,
    >)
        ensures
            r is Ok ==> invept_ran(kind, eptp),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.invept_after(post, c, kind, eptp, r) implies post.inv() by {
                    proofs::lemma_invept_after(s, post, c, kind, eptp, r, ws, rs, cs);
                }
            }
            r = super::invept(kind, eptp, Tracked(&mut m.hw), Ghost(c));
            proof {
                proofs::lemma_invept_after(s, m.hw@, c, kind, eptp, r, ws, rs, cs);
            }
        });
        r
    }

    /// Invalidates the translations by VPID that `kind` names, on processor `c`
    /// (`hardware::invvpid`).
    ///
    /// Trusted: `c` is this processor (docs/TRUSTED.md, "The machine").
    pub fn invvpid(&self, kind: InvvpidType, vpid: u16, addr: u64, Ghost(c): Ghost<CpuId>) -> (r:
        Result<(), VmFail>)
        ensures
            r is Ok ==> invvpid_ran(kind, vpid, addr),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.invvpid_after(post, c, kind, vpid, addr, r) implies post.inv() by {
                    proofs::lemma_invvpid_after(s, post, c, kind, vpid, addr, r, ws, rs, cs);
                }
            }
            r = super::invvpid(kind, vpid, addr, Tracked(&mut m.hw), Ghost(c));
            proof {
                proofs::lemma_invvpid_after(s, m.hw@, c, kind, vpid, addr, r, ws, rs, cs);
            }
        });
        r
    }

    /// Stores processor `c`'s state that VMLOAD loads in the VMCB at physical address `vmcb`, one
    /// of hv's VMCBs as `claim` says (`hardware::vmsave`).
    ///
    /// Trusted: `c` is this processor (docs/TRUSTED.md, "The machine").
    ///
    /// # Safety
    ///
    /// As for `hardware::vmsave`.
    pub unsafe fn vmsave(&self, vmcb: u64, Tracked(claim): Tracked<&Claim>, Ghost(c): Ghost<CpuId>)
        requires
            claim.vmcb() == vmcb,
        no_unwind
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(claim);
        }
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                claim.pt.agree(&m.claims);
                assert forall|post: State| #[trigger] s.vmsave_after(post, c, vmcb) implies post.inv() by {
                    proofs::lemma_vmsave_after(s, post, c, vmcb, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            unsafe { super::vmsave(vmcb, Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmsave_after(s, m.hw@, c, vmcb, ws, rs, cs);
            }
        });
    }

    /// Clears processor `c`'s global interrupt flag (`hardware::clgi`).
    ///
    /// Trusted: `c` is this processor (docs/TRUSTED.md, "The machine").
    ///
    /// # Safety
    ///
    /// As for `hardware::clgi`.
    pub unsafe fn clgi(&self, Ghost(c): Ghost<CpuId>)
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State| #[trigger] s.clgi_after(post, c) implies post.inv() by {
                    proofs::lemma_clgi_after(s, post, c, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            unsafe { super::clgi(Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_clgi_after(s, m.hw@, c, ws, rs, cs);
            }
        });
    }

    /// Gives the hardware the `size` bytes at physical address `base`, which `perm` covers, for
    /// `purpose`, and returns the receipt. What they hold becomes unknown to the model.
    pub fn give(
        &self,
        Tracked(perm): Tracked<PointsToRaw>,
        Ghost(base): Ghost<PhysAddr>,
        Ghost(purpose): Ghost<Purpose>,
        Ghost(size): Ghost<nat>,
    ) -> (receipt: Tracked<Receipt>)
        requires
            size > 0,
            perm.is_range(base as int, size as int),
            perm.provenance() == physical(),
        ensures
            receipt@.base() == base,
            receipt@.region() == (Region { purpose, size }),
            receipt@.active() is None,
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let tracked receipt;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                m.sync();
                let s = m.hw@;
                let rs = m.regions@;
                let region = Region { purpose, size };
                m.hw.hv_owned(&perm);
                assert forall|a: PhysAddr| base <= a < base + size implies {
                    &&& !s.labels.tables.contains(#[trigger] frame_number(a))
                    &&& !s.labels.filters.contains(frame_number(a))
                    &&& (s.labels.frames)(frame_number(a)) is Hv
                } by {
                    assert(perm.dom().contains(a as int));
                }
                m.hw.give(base, region, perm);
                proofs::lemma_give_holds(s, m.hw@, base, region, m.cpus@, rs, m.claims@);
                let tracked pt = m.regions.insert(base, Owned { region, active: None });
                receipt = Receipt { pt };
            }
        });
        Tracked(receipt)
    }

    /// Takes back the region of a VMCS that's active on no processor, whose receipt hv gives up
    /// (`Hardware::reclaim`), and returns the permission to it. The region stops being a VMCS.
    pub fn reclaim(&self, Tracked(receipt): Tracked<Receipt>) -> (perm: Tracked<PointsToRaw>)
        requires
            receipt.region().purpose == Purpose::Vmcs,
            receipt.active() is None,
        ensures
            perm@.is_range(receipt.base() as int, receipt.region().size as int),
            perm@.provenance() == physical(),
        no_unwind
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(&receipt);
        }
        let tracked perm;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                let s = m.hw@;
                let rs = m.regions@;
                let base = receipt.base();
                receipt.pt.agree(&m.regions);
                assert(s.owned.contains_key(base) && s.owned[base] == rs[base].region);
                assert(!s.in_use(base)) by {
                    if s.vmcss.contains_key(base) && s.vmcss[base].active is Some {
                        assert(rs[base].active == s.vmcss[base].active);
                    }
                }
                assert forall|c: CpuId| #[trigger]
                    s.cpus.contains_key(c) && !(s.cpus[c].activity is Firmware) implies s.cpus[c].current_vmcs()
                    != Some(base) by {
                    if s.cpus[c].current_vmcs() == Some(base) {
                        assert(s.vmcss.contains_key(base) && s.vmcss[base].active == Some(c));
                    }
                }
                crate::hardware::isolation::proofs::lemma_reclaim(s, base);
                perm = m.hw.reclaim(base);
                m.regions.delete_points_to(receipt.pt);
                proofs::lemma_reclaim_holds(s, m.hw@, base, m.cpus@, rs, m.claims@);
            }
        });
        Tracked(perm)
    }

    /// Labels the page at physical address `vmcb` as one of hv's VMCBs (`Labels`), and returns
    /// the claim.
    ///
    /// Trusted: hv holds the page for a VMCB that isn't claimed already, in memory that it keeps
    /// for itself, and the page holds no frame of hv's guests' tables or filters
    /// (`Hardware::unclaimed`; docs/TRUSTED.md, "hv's steps without the hardware's token"). hv's
    /// steps keep it so until the claim ends (`unclaim`).
    pub fn claim(&self, Ghost(vmcb): Ghost<PhysAddr>) -> (claim: Tracked<Claim>)
        ensures
            claim@.vmcb() == vmcb,
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let tracked claim;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                m.sync();
                let s = m.hw@;
                m.hw.unclaimed(vmcb);
                m.hw.claim(vmcb);
                proofs::lemma_relabel_holds(s, m.hw@, m.cpus@, m.regions@, m.claims@);
                proofs::lemma_claim_holds(m.hw@, vmcb, m.cpus@, m.regions@, m.claims@);
                assert(!m.claims@.contains_key(vmcb));
                let tracked pt = m.claims.insert(vmcb, ());
                claim = Claim { pt };
            }
        });
        Tracked(claim)
    }

    /// Ends `claim`, as when the control block that held its VMCB goes, which no processor runs:
    /// the page stops being one of hv's VMCBs (`Labels`).
    pub fn unclaim(&self, Tracked(claim): Tracked<Claim>)
        no_unwind
    {
        proof {
            use_type_invariant(self);
            use_type_invariant(&claim);
        }
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                let s = m.hw@;
                let cs = m.claims@;
                let vmcb = claim.vmcb();
                claim.pt.agree(&m.claims);
                m.hw.unclaim(vmcb);
                m.claims.delete_points_to(claim.pt);
                proofs::lemma_unclaim_holds(s, m.hw@, vmcb, m.cpus@, m.regions@, cs);
            }
        });
    }
}

/// A region that hv gave the hardware, by its base: the region, and the processor on which it
/// may be active as a VMCS, if any (`Owned`).
pub tracked struct Receipt {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    tracked pt: GhostPointsTo<PhysAddr, Owned>,
}

impl Receipt {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.pt.id() == ids().regions
    }

    /// The region's physical address.
    pub closed spec fn base(self) -> PhysAddr {
        self.pt.key()
    }

    /// The region.
    pub closed spec fn region(self) -> Region {
        self.pt.value().region
    }

    /// The processor on which the region may be active as a VMCS, if any.
    pub closed spec fn active(self) -> Option<CpuId> {
        self.pt.value().active
    }

    /// Whether it's the receipt of a VMCS's region, which may be active only on processor `c`.
    pub open spec fn vmcs_for(self, c: CpuId) -> bool {
        &&& self.region().purpose == Purpose::Vmcs
        &&& self.region().size >= PAGE
        &&& self.active() is None || self.active() == Some(c)
    }
}

/// A page that's one of hv's VMCBs (`Labels`), until hv ends the claim (`Handle::unclaim`).
pub tracked struct Claim {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    tracked pt: GhostPointsTo<PhysAddr, ()>,
}

impl Claim {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        self.pt.id() == ids().claims
    }

    /// The page's physical address.
    pub closed spec fn vmcb(self) -> PhysAddr {
        self.pt.key()
    }
}

/// A processor's hold on the hardware: it executes its VM instructions through it, and it keeps
/// the fields that the processor wrote to its current VMCS since it loaded it (`written`).
///
/// Trusted: each processor uses only its own (docs/TRUSTED.md, "The machine").
pub struct Core {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    inv: Tracked<&'static MachineInv>,
    #[allow(dead_code)]
    cpu: Ghost<CpuId>,
    #[allow(dead_code)]
    token: Tracked<GhostPointsTo<CpuId, Map<u32, u64>>>,
}

impl Core {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& is_machine(self.inv@)
        &&& self.token@.id() == ids().cpus
        &&& self.token@.key() == self.cpu@
    }

    /// The processor.
    pub closed spec fn cpu(&self) -> CpuId {
        self.cpu@
    }

    /// The fields that the processor wrote to its current VMCS, which it still holds.
    pub closed spec fn written(&self) -> Map<u32, u64> {
        self.token@.value()
    }

    /// A handle on the machine.
    pub fn handle(&self) -> (h: Handle)
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        Handle { inv: Tracked(self.inv.borrow()) }
    }

    /// Enters VMX root operation with the VMXON region at physical address `region`, which the
    /// hardware owns for one, as `receipt` says (`hardware::vmxon`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmxon`.
    pub unsafe fn vmxon(&mut self, region: u64, Tracked(receipt): Tracked<&Receipt>) -> (r: Result<
        (),
        VmFail,
    >)
        requires
            receipt.base() == region,
            receipt.region().purpose == Purpose::Vmxon,
            receipt.region().size >= PAGE,
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == old(self).written(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(receipt);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                receipt.pt.agree(&m.regions);
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.vmxon_after(post, c, region, r) implies post.inv() by {
                    proofs::lemma_vmxon_after(s, post, c, region, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe { super::vmxon(region, Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmxon_after(s, m.hw@, c, region, r, ws, rs, cs);
            }
        });
        r
    }

    /// Leaves VMX operation (`hardware::vmxoff`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmxoff`.
    pub unsafe fn vmxoff(&mut self) -> (r: Result<(), VmFail>)
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == if r is Ok {
                Map::empty()
            } else {
                old(self).written()
            },
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                self.token.borrow().agree(&m.cpus);
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.vmxoff_after(post, c, r) implies post.inv() by {
                    proofs::lemma_vmxoff_after(s, post, c, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe { super::vmxoff(Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmxoff_after(s, m.hw@, c, r, ws, rs, cs);
                if r is Ok {
                    self.token.borrow_mut().update(&mut m.cpus, Map::empty());
                    assert(m.cpus@ =~= ws.insert(c, Map::empty()));
                }
            }
        });
        r
    }

    /// Clears the VMCS at physical address `vmcs`, whose region the hardware owns, as `receipt`
    /// says (`hardware::vmclear`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmclear`.
    pub unsafe fn vmclear(&mut self, vmcs: u64, Tracked(receipt): Tracked<&mut Receipt>) -> (r:
        Result<(), VmFail>)
        requires
            old(receipt).base() == vmcs,
            old(receipt).vmcs_for(old(self).cpu()),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == if r is Ok {
                Map::empty()
            } else {
                old(self).written()
            },
            final(receipt).base() == vmcs,
            final(receipt).region() == old(receipt).region(),
            final(receipt).active() == if r is Ok {
                None
            } else {
                old(receipt).active()
            },
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&*receipt);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                self.token.borrow().agree(&m.cpus);
                receipt.pt.agree(&m.regions);
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.vmclear_after(post, c, vmcs, r) implies post.inv() by {
                    proofs::lemma_vmclear_after(s, post, c, vmcs, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe { super::vmclear(vmcs, Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmclear_after(s, m.hw@, c, vmcs, r, ws, rs, cs);
                if r is Ok {
                    self.token.borrow_mut().update(&mut m.cpus, Map::empty());
                    assert(m.cpus@ =~= ws.insert(c, Map::empty()));
                    let o = Owned { active: None, ..rs[vmcs] };
                    receipt.pt.update(&mut m.regions, o);
                    assert(m.regions@ =~= rs.insert(vmcs, o));
                }
            }
        });
        r
    }

    /// Makes the VMCS at physical address `vmcs`, whose region the hardware owns, as `receipt`
    /// says, active on the processor, and current (`hardware::vmptrld`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmptrld`.
    pub unsafe fn vmptrld(&mut self, vmcs: u64, Tracked(receipt): Tracked<&mut Receipt>) -> (r:
        Result<(), VmFail>)
        requires
            old(receipt).base() == vmcs,
            old(receipt).vmcs_for(old(self).cpu()),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == if r is Ok {
                Map::empty()
            } else {
                old(self).written()
            },
            final(receipt).base() == vmcs,
            final(receipt).region() == old(receipt).region(),
            final(receipt).active() == if r is Ok {
                Some(old(self).cpu())
            } else {
                old(receipt).active()
            },
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&*receipt);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                self.token.borrow().agree(&m.cpus);
                receipt.pt.agree(&m.regions);
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.vmptrld_after(post, c, vmcs, r) implies post.inv() by {
                    proofs::lemma_vmptrld_after(s, post, c, vmcs, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe { super::vmptrld(vmcs, Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmptrld_after(s, m.hw@, c, vmcs, r, ws, rs, cs);
                if r is Ok {
                    self.token.borrow_mut().update(&mut m.cpus, Map::empty());
                    assert(m.cpus@ =~= ws.insert(c, Map::empty()));
                    let o = Owned { active: Some(c), ..rs[vmcs] };
                    receipt.pt.update(&mut m.regions, o);
                    assert(m.regions@ =~= rs.insert(vmcs, o));
                }
            }
        });
        r
    }

    /// Reads the field with encoding `field` of the current VMCS (`hardware::vmread`).
    pub fn vmread(&self, field: u32) -> (r: Result<u64, VmFail>)
        ensures
            r matches Ok(value) ==> gave(field, value),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        self.handle().vmread(field, Ghost(self.cpu@))
    }

    /// Writes `value` to the field with encoding `field` of the current VMCS (`hardware::vmwrite`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmwrite`.
    pub unsafe fn vmwrite(&mut self, field: u32, value: u64) -> (r: Result<(), VmFail>)
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == if r is Ok {
                written_after(old(self).written(), field, value)
            } else {
                old(self).written()
            },
            r is Ok ==> wrote(field, value),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                self.token.borrow().agree(&m.cpus);
                assert forall|post: State, r: Result<(), VmFail>|
                    #[trigger] s.vmwrite_after(post, c, field, value, r) implies post.inv() by {
                    proofs::lemma_vmwrite_after(s, post, c, field, value, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe { super::vmwrite(field, value, Tracked(&mut m.hw), Ghost(c)) };
            proof {
                proofs::lemma_vmwrite_after(s, m.hw@, c, field, value, r, ws, rs, cs);
                if r is Ok {
                    let w = written_after(ws[c], field, value);
                    self.token.borrow_mut().update(&mut m.cpus, w);
                    assert(m.cpus@ =~= ws.insert(c, w));
                }
            }
        });
        r
    }

    /// Launches the guest of the current VMCS, whose controls the processor wrote (`entry_ready`),
    /// on the EPT that they name, which it leases until its next VM entry (`hardware::vmlaunch`).
    /// The controls make the guest's NMIs and its writes of the x2APIC ICR exit, and its physical
    /// interrupts too if it's one of hv's children (`interrupts_ready`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmlaunch`, which takes `child` and `icr`. hv keeps the EPT that the
    /// current VMCS names as one of its guests' tables (docs/TRUSTED.md, "hv's steps without the
    /// hardware's token").
    pub unsafe fn vmlaunch(
        &mut self,
        gprs: &mut VmxGprs,
        gate: Option<&AtomicU32>,
        switch: &mut VmxSwitch,
        Ghost(child): Ghost<bool>,
        Ghost(icr): Ghost<u64>,
    ) -> (r: Result<VmxEntry, VmFail>)
        requires
            entry_ready(old(self).written()),
            interrupts_ready(old(self).written(), child, icr),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == entered(old(self).written(), r),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                self.token.borrow().agree(&m.cpus);
                m.lease(Root::Ept(m.cpus@[c][FIELD_EPTP]), c);
            }
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: Result<VmxEntry, VmFail>|
                    #![trigger s.vm_entry_after(post, c, false, child, icr, r)]
                    s.vm_entry_after(post, c, false, child, icr, r) implies post.inv() by {
                    proofs::lemma_vm_entry_after(s, post, c, false, child, icr, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe {
                super::vmlaunch(
                    gprs,
                    gate,
                    switch,
                    Tracked(&mut m.hw),
                    Ghost(c),
                    Ghost(child),
                    Ghost(icr),
                )
            };
            proof {
                proofs::lemma_vm_entry_after(s, m.hw@, c, false, child, icr, r, ws, rs, cs);
                let w = entered(ws[c], r);
                self.token.borrow_mut().update(&mut m.cpus, w);
                assert(m.cpus@ =~= ws.insert(c, w));
            }
        });
        r
    }

    /// Resumes the guest of the current VMCS, as `vmlaunch` launches one (`hardware::vmresume`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmresume`, and as for `vmlaunch`.
    pub unsafe fn vmresume(
        &mut self,
        gprs: &mut VmxGprs,
        gate: Option<&AtomicU32>,
        switch: &mut VmxSwitch,
        Ghost(child): Ghost<bool>,
        Ghost(icr): Ghost<u64>,
    ) -> (r: Result<VmxEntry, VmFail>)
        requires
            entry_ready(old(self).written()),
            interrupts_ready(old(self).written(), child, icr),
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == entered(old(self).written(), r),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost c = self.cpu@;
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                self.token.borrow().agree(&m.cpus);
                m.lease(Root::Ept(m.cpus@[c][FIELD_EPTP]), c);
            }
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: Result<VmxEntry, VmFail>|
                    #![trigger s.vm_entry_after(post, c, true, child, icr, r)]
                    s.vm_entry_after(post, c, true, child, icr, r) implies post.inv() by {
                    proofs::lemma_vm_entry_after(s, post, c, true, child, icr, r, ws, rs, cs);
                }
            }
            // SAFETY: the caller's.
            r = unsafe {
                super::vmresume(
                    gprs,
                    gate,
                    switch,
                    Tracked(&mut m.hw),
                    Ghost(c),
                    Ghost(child),
                    Ghost(icr),
                )
            };
            proof {
                proofs::lemma_vm_entry_after(s, m.hw@, c, true, child, icr, r, ws, rs, cs);
                let w = entered(ws[c], r);
                self.token.borrow_mut().update(&mut m.cpus, w);
                assert(m.cpus@ =~= ws.insert(c, w));
            }
        });
        r
    }

    /// Invalidates the translations derived from EPT that `kind` names (`hardware::invept`).
    pub fn invept(&self, kind: InveptType, eptp: u64) -> (r: Result<(), VmFail>)
        ensures
            r is Ok ==> invept_ran(kind, eptp),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        self.handle().invept(kind, eptp, Ghost(self.cpu@))
    }

    /// Invalidates the translations by VPID that `kind` names (`hardware::invvpid`).
    pub fn invvpid(&self, kind: InvvpidType, vpid: u16, addr: u64) -> (r: Result<(), VmFail>)
        ensures
            r is Ok ==> invvpid_ran(kind, vpid, addr),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        self.handle().invvpid(kind, vpid, addr, Ghost(self.cpu@))
    }

    /// Points the processor's VM_HSAVE_PA at the host save area at physical address `hsave`, which
    /// the hardware owns for one, as `receipt` says (`hardware::write_hsave_pa`). It's the only
    /// way for verified code to write the MSR, so that VMRUN, which stores hv's state where the
    /// MSR points (`vmrun_guest`), can't store it in a frame of hv's guests' tables or in one of
    /// its VMCBs.
    ///
    /// # Safety
    ///
    /// As for `hardware::write_hsave_pa`.
    pub unsafe fn set_host_save(&self, hsave: u64, Tracked(receipt): Tracked<&Receipt>)
        requires
            receipt.base() == hsave,
            receipt.region().purpose == Purpose::HostSave,
            receipt.region().size >= PAGE,
        no_unwind
    {
        // SAFETY: the caller's.
        unsafe { super::write_hsave_pa(hsave) };
    }

    /// Runs the guest of the VMCB at physical address `vmcb`, one of hv's VMCBs as `claim` says,
    /// whose controls are `controls`: nested paging, on a table that the processor leases until
    /// its next VMRUN, and an ASID other than 0, and they make the guest's NMIs and its writes of
    /// the x2APIC ICR exit, and its physical interrupts too if it's one of hv's children
    /// (`svm_interrupts_ready`). A TLB control other than 01h, which flushes every ASID's mappings,
    /// commits the processor to the VMRUN (`Hardware::stands`). The processor's host save area is
    /// at the base of `hsave`, which the hardware owns for one (`hardware::vmrun_guest`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmrun_guest`, which takes `child` and `icr`. The VMCB's controls are
    /// `controls`, and the processor's VM_HSAVE_PA is `hsave`'s base, as that wrapper takes them:
    /// the value that `set_host_save` wrote there on this processor, which nothing has changed
    /// since. hv keeps the tables at `controls.ncr3` as one of its guests', and, unless the TLB
    /// control is 01h, what the processor caches under the ASID came from walks of those tables
    /// since it last flushed them (docs/TRUSTED.md, "hv's steps without the hardware's token", and
    /// `Hardware::stands`'s row).
    #[allow(clippy::too_many_arguments, reason = "VMRUN's operands, and the claim and ghosts")]
    pub unsafe fn vmrun_guest(
        &mut self,
        gprs: &mut SvmGprs,
        vmcb: u64,
        host: u64,
        gate: Option<&AtomicU32>,
        switch: &mut SvmSwitch,
        kick: Option<&Kick<'_>>,
        Tracked(claim): Tracked<&Claim>,
        Ghost(controls): Ghost<SvmControls>,
        Tracked(hsave): Tracked<&Receipt>,
        Ghost(child): Ghost<bool>,
        Ghost(icr): Ghost<u64>,
    ) -> (r: SvmEntry)
        requires
            claim.vmcb() == vmcb,
            controls.nested,
            controls.asid != 0,
            svm_interrupts_ready(controls, child, icr),
            hsave.region().purpose == Purpose::HostSave,
            hsave.region().size >= PAGE,
        ensures
            final(self).cpu() == old(self).cpu(),
            final(self).written() == Map::<u32, u64>::empty(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(claim);
            use_type_invariant(hsave);
        }
        let ghost c = self.cpu@;
        let ghost hsave_pa = hsave.base();
        let r;
        open_atomic_invariant!(self.inv.borrow() => m => {
            proof {
                self.token.borrow().agree(&m.cpus);
                claim.pt.agree(&m.claims);
                hsave.pt.agree(&m.regions);
                m.lease(Root::Npt(controls.ncr3), c);
                if controls.tlb_control != 1 {
                    m.commit(c, controls.asid, controls.ncr3);
                } else {
                    m.uncommit(c);
                }
            }
            let ghost s = m.hw@;
            let ghost ws = m.cpus@;
            let ghost rs = m.regions@;
            let ghost cs = m.claims@;
            proof {
                assert forall|post: State, r: SvmEntry|
                    #[trigger] s.svm_entry_after(
                        post,
                        c,
                        vmcb,
                        host,
                        controls,
                        hsave_pa,
                        child,
                        icr,
                        r,
                    ) implies post.inv() by {
                    proofs::lemma_svm_entry_after(
                        s,
                        post,
                        c,
                        vmcb,
                        host,
                        controls,
                        hsave_pa,
                        child,
                        icr,
                        r,
                        ws,
                        rs,
                        cs,
                    );
                }
            }
            // SAFETY: the caller's.
            r = unsafe {
                super::vmrun_guest(
                    gprs,
                    vmcb,
                    host,
                    gate,
                    switch,
                    kick,
                    Tracked(&mut m.hw),
                    Ghost(c),
                    Ghost(controls),
                    Ghost(hsave_pa),
                    Ghost(child),
                    Ghost(icr),
                )
            };
            proof {
                proofs::lemma_svm_entry_after(
                    s,
                    m.hw@,
                    c,
                    vmcb,
                    host,
                    controls,
                    hsave_pa,
                    child,
                    icr,
                    r,
                    ws,
                    rs,
                    cs,
                );
                self.token.borrow_mut().update(&mut m.cpus, Map::empty());
                assert(m.cpus@ =~= ws.insert(c, Map::empty()));
                m.uncommit(c);
            }
        });
        r
    }

    /// Stores the processor's state that VMLOAD loads in the VMCB at physical address `vmcb`, one
    /// of hv's VMCBs as `claim` says (`hardware::vmsave`).
    ///
    /// # Safety
    ///
    /// As for `hardware::vmsave`.
    pub unsafe fn vmsave(&self, vmcb: u64, Tracked(claim): Tracked<&Claim>)
        requires
            claim.vmcb() == vmcb,
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        // SAFETY: the caller's.
        unsafe { self.handle().vmsave(vmcb, Tracked(claim), Ghost(self.cpu@)) }
    }

    /// Clears the global interrupt flag (`hardware::clgi`).
    ///
    /// # Safety
    ///
    /// As for `hardware::clgi`.
    pub unsafe fn clgi(&self)
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        // SAFETY: the caller's.
        unsafe { self.handle().clgi(Ghost(self.cpu@)) }
    }
}

/// The application processors' holds on the hardware, which each takes once (`take`).
pub struct Aps {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    inv: Tracked<&'static MachineInv>,
    #[allow(dead_code)]
    rest: Tracked<GhostSubmap<CpuId, Map<u32, u64>>>,
}

impl Aps {
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        &&& is_machine(self.inv@)
        &&& self.rest@.id() == ids().cpus
        &&& forall|c: CpuId| #[trigger]
            self.rest@@.contains_key(c) ==> self.rest@@[c] == Map::<u32, u64>::empty()
    }

    /// The processors whose holds it still has.
    pub closed spec fn cpus(&self) -> Set<CpuId> {
        self.rest@.dom()
    }

    /// Takes processor `c`'s hold.
    pub fn take(&mut self, Ghost(c): Ghost<CpuId>) -> (core: Core)
        requires
            old(self).cpus().contains(c),
        ensures
            final(self).cpus() == old(self).cpus().remove(c),
            core.cpu() == c,
            core.written() == Map::<u32, u64>::empty(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let tracked token = self.rest.borrow_mut().split_points_to(c);
        Core { inv: Tracked(self.inv.borrow()), cpu: Ghost(c), token: Tracked(token) }
    }
}

/// Boots the hardware (`hardware::boot`) and makes the machine's invariant around it. Returns the
/// bootstrap processor's hold on it, the application processors', and the permission to the rest
/// of physical memory but address 0.
///
/// # Safety
///
/// As for `hardware::boot`: hv calls this once, on its bootstrap processor, before it starts
/// another, and `tables` and `size` cover the page tables that CR3 points to, which aren't at
/// address 0.
// Only ghost code reads `bsp` and `hw`, and plain builds erase ghost code.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn start(tables: u64, size: u64) -> (r: (Core, Aps, Tracked<PointsToRaw>))
    ensures
        r.0.written() == Map::<u32, u64>::empty(),
        !r.1.cpus().contains(r.0.cpu()),
        r.2@.provenance() == physical(),
        r.2@.dom() == set_int_range(1, PHYS_END).difference(
            set_int_range(tables as int, tables + size),
        ),
{
    // SAFETY: the caller's.
    let (bsp, hw, rest) = unsafe { super::boot(tables, size) };
    let ghost bsp = bsp@;
    let tracked hw = hw.get();
    let tracked inv: &'static MachineInv;
    let tracked token;
    let tracked aps;
    proof {
        super::isolation::proofs::lemma_booted_safe(hw@, bsp, tables, size as nat);
        let ws = Map::new(hw@.cpus.dom(), |c: CpuId| Map::<u32, u64>::empty());
        let tracked (cpus, mut sub) = GhostMapAuth::<CpuId, Map<u32, u64>>::new(ws);
        let tracked (regions, _) = GhostMapAuth::<PhysAddr, Owned>::new(Map::empty());
        let tracked (claims, _) = GhostMapAuth::<PhysAddr, ()>::new(Map::empty());
        let k = Ids { cpus: cpus.id(), regions: regions.id(), claims: claims.id() };
        fix_ids(k);
        proofs::lemma_booted_holds(hw@, bsp, tables, size as nat, ws);
        token = sub.split_points_to(bsp);
        aps = sub;
        let tracked m = Machine { hw, cpus, regions, claims };
        inv = vstd::modes::tracked_static_ref(AtomicInvariant::new(k, m, MACHINE_NS));
    }
    let core = Core { inv: Tracked(inv), cpu: Ghost(bsp), token: Tracked(token) };
    let aps = Aps { inv: Tracked(inv), rest: Tracked(aps) };
    (core, aps, rest)
}

} // verus!
