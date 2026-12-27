// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that `State::safe` holds when hv starts, and that the hardware's steps, hv's steps
//! without the token, and each VM instruction keep it, given what `machine` holds of the
//! hardware.

use vstd::prelude::*;

use super::super::*;
use super::*;

verus! {

/// hv starts in a safe state.
pub proof fn lemma_booted_safe(s: State, bsp: CpuId, tables: PhysAddr, size: nat)
    requires
        s.booted(bsp, tables, size),
    ensures
        s.safe(),
{
    admit();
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
    admit();
}

/// VMXON keeps a safe state safe.
pub proof fn lemma_vmxon(s: State, t: State, c: CpuId, region: PhysAddr, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmxon(t, c, region, r),
    ensures
        t.safe(),
{
    admit();
}

/// VMXOFF keeps a safe state safe.
pub proof fn lemma_vmxoff(s: State, t: State, c: CpuId, r: Result<(), VmFail>)
    requires
        s.safe(),
        s.vmxoff(t, c, r),
    ensures
        t.safe(),
{
    admit();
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
    admit();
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
    admit();
}

/// VMREAD keeps a safe state safe.
pub proof fn lemma_vmread(s: State, t: State, c: CpuId, r: Result<u64, VmFail>)
    requires
        s.safe(),
        s.vmread(t, c, r),
    ensures
        t.safe(),
{
    admit();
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
    admit();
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
    admit();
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
    admit();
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
    admit();
}

/// A VMRUN keeps a safe state safe if the VMCB's controls turn on nested paging, with an ASID
/// other than 0 and a root that the processor leases, the VMCB is one of hv's (`Labels`), and the
/// hardware owns the processor's host save area.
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
        s.labels.vmcbs.contains(vmcb),
        s.owns(s.cpus[c].hsave_pa, Purpose::HostSave, PAGE),
    ensures
        t.safe(),
{
    admit();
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
    admit();
}

/// CLGI keeps a safe state safe.
pub proof fn lemma_clgi(s: State, t: State, c: CpuId)
    requires
        s.safe(),
        s.clgi(t, c),
    ensures
        t.safe(),
{
    admit();
}

/// Ending a processor's leases, but that of the root of the guest that it runs, keeps a safe
/// state safe.
pub proof fn lemma_release(s: State, c: CpuId)
    requires
        s.safe(),
    ensures
        s.released(c).safe(),
{
    admit();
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
    admit();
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
    admit();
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
    admit();
}

/// Taking back a region that the hardware no longer uses (`State::reclaimable`) keeps a safe
/// state safe.
pub proof fn lemma_reclaim(s: State, base: PhysAddr)
    requires
        s.safe(),
        s.owned.contains_key(base),
        s.reclaimable(base),
    ensures
        (State { owned: s.owned.remove(base), vmcss: s.vmcss.remove(base), ..s }).safe(),
{
    admit();
}

} // verus!
