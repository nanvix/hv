// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `run` knows a VMCS to hold, so that it can skip writes that wouldn't change it (VMCS option
//! B): the VMCS's model (`hv_intrinsics::vmx::Held`), with a copy of its host-state fields as `run`
//! last wrote them (`HostKey`). The copy holds only while the model has every host-state field
//! with the copy's value (`Known::inv`), so host state that equals the copy is in the VMCS
//! already. Every host-state field that `run` writes survives an entry
//! (`hv_intrinsics::vmx::survives`), so the copy does too.

use hv_intrinsics::vmx::Held;
use vstd::prelude::*;

use crate::vmcs::Vmcs;

verus! {

/// The host-state fields of a shadow, with host IA32_SYSENTER_CS, as `run` writes them.
#[derive(Clone, Copy)]
pub struct HostKey {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub rip: u64,
    pub cs: u16,
    pub ss: u16,
    pub ds: u16,
    pub es: u16,
    pub fs: u16,
    pub gs: u16,
    pub tr: u16,
    pub fs_base: u64,
    pub gs_base: u64,
    pub tr_base: u64,
    pub gdtr_base: u64,
    pub idtr_base: u64,
    pub sysenter_cs: u32,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub pat: u64,
    pub efer: u64,
}

/// What `run` knows its VMCS to hold: the model, and the copy of the host-state fields, which the
/// VMCS holds while it's kept (`inv`).
pub struct Known {
    pub(crate) model: Held,
    pub(crate) host: Option<HostKey>,
}

/// Shadow `v`'s host-state fields.
pub fn host(v: &Vmcs) -> (k: HostKey)
    ensures
        k == super::spec::host_of(*v),
{
    let h = &v.checked.host;
    HostKey {
        cr0: h.cr0,
        cr3: h.cr3,
        cr4: h.cr4,
        rip: h.rip,
        cs: h.cs,
        ss: h.ss,
        ds: h.ds,
        es: h.es,
        fs: h.fs,
        gs: h.gs,
        tr: h.tr,
        fs_base: h.fs_base,
        gs_base: h.gs_base,
        tr_base: h.tr_base,
        gdtr_base: h.gdtr_base,
        idtr_base: h.idtr_base,
        sysenter_cs: v.unchecked.host_sysenter_cs,
        sysenter_esp: h.sysenter_esp,
        sysenter_eip: h.sysenter_eip,
        pat: h.pat,
        efer: h.efer,
    }
}

/// Whether `a` and `b` are the same host-state fields.
fn same_host(a: &HostKey, b: &HostKey) -> (r: bool)
    ensures
        r == (*a == *b),
{
    a.cr0 == b.cr0 && a.cr3 == b.cr3 && a.cr4 == b.cr4 && a.rip == b.rip && a.cs == b.cs && a.ss
        == b.ss && a.ds == b.ds && a.es == b.es && a.fs == b.fs && a.gs == b.gs && a.tr == b.tr
        && a.fs_base == b.fs_base && a.gs_base == b.gs_base && a.tr_base == b.tr_base && a.gdtr_base
        == b.gdtr_base && a.idtr_base == b.idtr_base && a.sysenter_cs == b.sysenter_cs
        && a.sysenter_esp == b.sysenter_esp && a.sysenter_eip == b.sysenter_eip && a.pat == b.pat
        && a.efer == b.efer
}

impl Known {
    /// What hv knows the VMCS to hold, by field encoding (`Held::fields`).
    pub open(crate) spec fn fields(&self) -> Map<u32, u64> {
        self.model.fields()
    }

    /// The knowledge of a VMCS that hv knows nothing of yet.
    pub fn unknown() -> (k: Known)
        ensures
            k.fields() == Map::<u32, u64>::empty(),
    {
        Known { model: Held::unknown(), host: None }
    }

    /// Whether the VMCS holds host-state fields `k` (`spec::host_known`).
    pub(crate) fn knows_host(&self, k: &HostKey) -> (r: bool)
        ensures
            r ==> super::spec::host_known(self.fields(), *k),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.host {
            Some(copy) => same_host(copy, k),
            None => false,
        }
    }

    /// Drops the copy of the host-state fields, before `run` writes them.
    pub(crate) fn forget_host(&mut self)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).host is None,
    {
        self.host = None;
    }

    /// Keeps `k` as the host-state fields, which the VMCS holds.
    pub(crate) fn remember_host(&mut self, k: HostKey)
        requires
            super::spec::host_known(old(self).fields(), k),
        ensures
            final(self).fields() == old(self).fields(),
            final(self).host == Some(k),
    {
        self.host = Some(k);
    }
}

} // verus!
