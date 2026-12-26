// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VM instructions as hv executed them before the machine's invariant (`machine`): without the
//! hardware's token, which these make up. Temporary, while hv-vmx, hv-svm, and hv move to
//! `machine`'s `Core`s and `Handle`s; then this goes.

use core::sync::atomic::AtomicU32;

use vstd::prelude::*;

use crate::svm::{Entry as SvmEntry, Gprs as SvmGprs, Kick, Switch as SvmSwitch};
use crate::vmx::{
    Entry as VmxEntry, Gprs as VmxGprs, InveptType, InvvpidType, Switch as VmxSwitch, VmFail,
};
#[cfg(verus_only)]
use crate::vmx::{gave, invept_ran, invvpid_ran, wrote};

verus! {

/// `hardware::vmxon`, without the token.
///
/// # Safety
///
/// As for `hardware::vmxon`.
#[verifier::external_body]
pub unsafe fn vmxon(region: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmxon(region, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmxoff`, without the token.
///
/// # Safety
///
/// As for `hardware::vmxoff`.
#[verifier::external_body]
pub unsafe fn vmxoff() -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmxoff(Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmclear`, without the token.
///
/// # Safety
///
/// As for `hardware::vmclear`.
#[verifier::external_body]
pub unsafe fn vmclear(vmcs: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmclear(vmcs, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmptrld`, without the token.
///
/// # Safety
///
/// As for `hardware::vmptrld`.
#[verifier::external_body]
pub unsafe fn vmptrld(vmcs: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmptrld(vmcs, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmread`, without the token.
#[verifier::external_body]
pub fn vmread(field: u32) -> (r: Result<u64, VmFail>)
    ensures
        r matches Ok(value) ==> gave(field, value),
    opens_invariants none
    no_unwind
{
    super::vmread(field, Tracked::assume_new(), Ghost::assume_new())
}

/// `hardware::vmwrite`, without the token.
///
/// # Safety
///
/// As for `hardware::vmwrite`.
#[verifier::external_body]
pub unsafe fn vmwrite(field: u32, value: u64) -> (r: Result<(), VmFail>)
    ensures
        r is Ok ==> wrote(field, value),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmwrite(field, value, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmlaunch`, without the token.
///
/// # Safety
///
/// As for `hardware::vmlaunch`.
#[verifier::external_body]
pub unsafe fn vmlaunch(
    gprs: &mut VmxGprs,
    gate: Option<&AtomicU32>,
    switch: &mut VmxSwitch,
) -> Result<VmxEntry, VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmlaunch(gprs, gate, switch, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::vmresume`, without the token.
///
/// # Safety
///
/// As for `hardware::vmresume`.
#[verifier::external_body]
pub unsafe fn vmresume(
    gprs: &mut VmxGprs,
    gate: Option<&AtomicU32>,
    switch: &mut VmxSwitch,
) -> Result<VmxEntry, VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmresume(gprs, gate, switch, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::invept`, without the token.
#[verifier::external_body]
pub fn invept(kind: InveptType, eptp: u64) -> (r: Result<(), VmFail>)
    ensures
        r is Ok ==> invept_ran(kind, eptp),
    opens_invariants none
    no_unwind
{
    super::invept(kind, eptp, Tracked::assume_new(), Ghost::assume_new())
}

/// `hardware::invvpid`, without the token.
#[verifier::external_body]
pub fn invvpid(kind: InvvpidType, vpid: u16, addr: u64) -> (r: Result<(), VmFail>)
    ensures
        r is Ok ==> invvpid_ran(kind, vpid, addr),
    opens_invariants none
    no_unwind
{
    super::invvpid(kind, vpid, addr, Tracked::assume_new(), Ghost::assume_new())
}

/// `hardware::vmrun_guest`, without the token.
///
/// # Safety
///
/// As for `hardware::vmrun_guest`.
#[verifier::external_body]
pub unsafe fn vmrun_guest(
    gprs: &mut SvmGprs,
    vmcb: u64,
    host: u64,
    gate: Option<&AtomicU32>,
    switch: &mut SvmSwitch,
    kick: Option<&Kick<'_>>,
) -> SvmEntry
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe {
        super::vmrun_guest(
            gprs,
            vmcb,
            host,
            gate,
            switch,
            kick,
            Tracked::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        )
    }
}

/// `hardware::vmsave`, without the token.
///
/// # Safety
///
/// As for `hardware::vmsave`.
#[verifier::external_body]
pub unsafe fn vmsave(vmcb: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::vmsave(vmcb, Tracked::assume_new(), Ghost::assume_new()) }
}

/// `hardware::clgi`, without the token.
///
/// # Safety
///
/// As for `hardware::clgi`.
#[verifier::external_body]
pub unsafe fn clgi()
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller's.
    unsafe { super::clgi(Tracked::assume_new(), Ghost::assume_new()) }
}

} // verus!
