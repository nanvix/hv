// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a CPU holds of a child's VP, and of the root, in the registers that hv-vp and its host switch
//! around the VP's runs in a dispatch (`spec::software_switched`, T6, #3026): XCR0, the XSAVE
//! components that a child may have, and `SWITCHED_MSRS`, but for the ones that the backend switches.
//!
//! hv's DispatchVp glue loads the VP's before its first run (`child::Host::enter`), and saves them and
//! loads the root's after its last (`leave`). Their contracts say so of hv-virt's token for the CPU
//! (`Held`), in the words of this module: `switched_in`, `switched_out`, and `given_back`.

use hv_virt::held::Held;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use hv_hwspec::regs::Reg as HwReg;
#[cfg(verus_keep_ghost)]
use hv_spec::abi::xsave::has;
#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::SyscallMsrs;
#[cfg(verus_keep_ghost)]
use hv_virt::held::software;

#[cfg(verus_keep_ghost)]
use super::IA32_XSS;
#[cfg(verus_keep_ghost)]
use super::spec::software_switched;
#[cfg(verus_keep_ghost)]
use super::view::{loaded, msr_slot};
#[cfg(verus_keep_ghost)]
use crate::record::Record;

verus! {

/// What a dispatch's host keeps of the root's, in the registers that hv switches itself, while the CPU
/// holds a VP's there. The host has one place for it, so each dispatch has one of these, which says that
/// it's empty: `child::Host::enter` fills it, and `leave` gives the root its own back from it. So no
/// second `enter` can have the host keep the VP's in place of the root's.
pub tracked struct RootHeld {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost root: Option<Held>,
}

impl RootHeld {
    /// What the CPU held before `enter`, if the host keeps it.
    pub closed spec fn root(self) -> Option<Held> {
        self.root
    }
}

/// What XRSTOR leaves in XSAVE component `i` from an area with components `e`, whose state the model has
/// as `state` (`view::loaded`): a number that stands for the component's state, as XSAVEC would store it,
/// in `Held`'s form. No proof needs to know it, only that it goes by these: `state` has each byte of the
/// area that XRSTOR reads but XCOMP_BV's, which `e` fixes (hv-spec's `xsave::rest`), and a component
/// that `state`'s XSTATE_BV lacks gets its initial configuration.
pub uninterp spec fn component(e: u64, state: Seq<int>, i: u8) -> int;

/// What the CPU must hold in register `r`, one that hv-vp and its host switch, for the VP of record
/// `rec` to run on its own registers, as a number in `Held`'s form: the record's XCR0 and MSRs, and what
/// XRSTOR loads from its XSAVE area.
pub open spec fn due<B: ControlBlock>(rec: Record<B>, r: HwReg) -> int {
    match r {
        HwReg::Xcr0 => rec.xcr0 as int,
        HwReg::Xstate(i) => component(rec.limits.features, loaded(rec, r), i),
        HwReg::Msr(index) => rec.msrs[msr_slot(index)] as int,
        _ => 0,
    }
}

/// The CPU holds, `held`, what's `due` to the VP of record `rec` in each register that hv-vp and its host
/// switch.
pub open spec fn holds<B: ControlBlock>(held: Held, rec: Record<B>) -> bool {
    forall|r: HwReg| software_switched::<B>(r) ==> #[trigger] held.at(r) == due(rec, r)
}

/// The CPU holds, `after`, what it held before, `root`, in each register that hv-vp and its host switch.
pub open spec fn given_back<B: ControlBlock>(root: Held, after: Held) -> bool {
    forall|r: HwReg| software_switched::<B>(r) ==> #[trigger] after.at(r) == root.at(r)
}

/// `child::Host::leave` takes register `r` back into record `rec` from the CPU: an MSR but IA32_XSS, and
/// an XSAVE component that the VP's CPUID enables. The record has the VP's XCR0 and IA32_XSS already,
/// since a child's accesses to them exit, and hv keeps both alike.
pub open spec fn taken_back<B: ControlBlock>(rec: Record<B>, r: HwReg) -> bool {
    match r {
        HwReg::Xstate(i) => has(rec.limits.features, i as nat),
        HwReg::Msr(index) => index != IA32_XSS,
        _ => false,
    }
}

/// Record `b`, which is `a` as `child::Host::enter` left it, has the SYSCALL MSRs of `a` in its control
/// block, where the backend switches them, and the CPU `holds`, `held`, what's due to the VP in the rest.
pub open spec fn switched_in<B: ControlBlock>(a: Record<B>, b: Record<B>, held: Held) -> bool {
    &&& holds(held, a)
    &&& B::switches_syscall() ==> b.block.guest().syscall == Some(syscalls(a))
}

/// Record `rec` has what its VP has while it runs, in each register that hv takes back into a record: what
/// the CPU holds, `held`, in the ones that hv-vp and its host switch (`taken_back`), and what the record's
/// control block has of the SYSCALL MSRs, where the backend switches those.
pub open spec fn stands<B: ControlBlock>(rec: Record<B>, held: Held) -> bool {
    &&& forall|r: HwReg|
        software_switched::<B>(r) && taken_back(rec, r) ==> #[trigger] held.at(r) == due(rec, r)
    &&& B::switches_syscall() ==> rec.block.guest().syscall == Some(syscalls(rec))
}

/// Record `b`, which is `a` as `child::Host::leave` left it, `stands` for what the VP had as the CPU held
/// `held`, and has the XCR0 and IA32_XSS that `a` had.
pub open spec fn switched_out<B: ControlBlock>(a: Record<B>, b: Record<B>, held: Held) -> bool {
    &&& stands(b, held)
    &&& b.xcr0 == a.xcr0 && b.msrs[6] == a.msrs[6]
}

/// What a CPU holds in the registers that hv switches itself (`held`), beside the XCR0 and the IA32_XSS
/// that the VP's record has then. The VP sets these two only through exits, and hv changes the CPU's and
/// the record's together.
pub struct Switched {
    pub held: Held,
    pub xcr0: u64,
    pub xss: u64,
}

impl Switched {
    /// While the CPU holds `held`, and the VP's record is `rec`.
    pub open spec fn of<B: ControlBlock>(held: Held, rec: Record<B>) -> Self {
        Switched { held, xcr0: rec.xcr0, xss: rec.msrs[6] }
    }

    /// From here to `now`, hv changed nothing that the CPU holds in these registers, of the ones that
    /// backend `B` leaves alone, but may have set the VP's XCR0 and IA32_XSS, as an exit of the VP's asked
    /// (`own::handle`): of each, either the CPU and the record have the same as before, or the CPU holds
    /// what the record has now.
    pub open spec fn reloads<B: ControlBlock>(self, now: Self) -> bool {
        let (a, b, xss) = (self.held, now.held, HwReg::Msr(IA32_XSS));
        &&& forall|r: HwReg|
            #![trigger b.at(r)]
            #![trigger a.at(r)]
            software(r) && B::untouched(r) && !(r is Xcr0) && r != xss ==> b.at(r) == a.at(r)
        &&& b.at(HwReg::Xcr0) == now.xcr0 || b.at(HwReg::Xcr0) == a.at(HwReg::Xcr0) && now.xcr0
            == self.xcr0
        &&& b.at(xss) == now.xss || b.at(xss) == a.at(xss) && now.xss == self.xss
    }
}

/// The SYSCALL MSRs and IA32_KERNEL_GS_BASE of record `rec`, as a control block holds them.
pub open spec fn syscalls<B: ControlBlock>(rec: Record<B>) -> SyscallMsrs {
    SyscallMsrs {
        star: rec.msrs[0],
        lstar: rec.msrs[1],
        cstar: rec.msrs[2],
        fmask: rec.msrs[3],
        kernel_gs_base: rec.msrs[4],
    }
}

} // verus!
