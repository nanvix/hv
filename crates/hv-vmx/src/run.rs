// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Running a guest from a VMCS shadow on the processor that runs this code (SDM Vol. 3C Chapters
//! 27 to 30), through hv-intrinsics' trusted wrappers: writing the shadow to the current VMCS,
//! entering the guest, and reading the exit and the guest state back.
//!
//! T8 holds at the hardware: `run` enters only with a shadow that passes
//! `vm_entry_checks_pass`, and first writes every field that the check reads to the current VMCS.
//! `write_fields` records its writes as it makes them (`record`), and the step that enters requires
//! that record and uses it up (`Prepared`). So every entry of hv's passes the checks on what the
//! VMCS then holds, whatever it held before in the fields that `run` doesn't write
//! (`proofs::lemma_t8`). The record holds the CPU's check of the root that the VMCS's EPT pointer
//! names (`Refreshed`, T4), which `write_fields` takes: so one check buys one write of the VMCS, and
//! one entry. The controls that it writes make the guest's NMIs exit, its physical interrupts too
//! if it's a child's, and its writes of the x2APIC ICR, through its filter's MSR bitmap
//! (`Filter::inv`), as each entry requires (T5, `hardware::machine::interrupts_ready`).
//! After the exit it reads the guest state back, so the shadow's guest state stays the one that
//! the processor holds, and the next entry checks it again, but for the CR0 and CR4 bits that hv
//! owns, which it puts back (`keep_owned`). The shadow's controls stay the caller's: they say how
//! the next entry goes (`run`).
//!
//! No VM transition switches CR2, DR0 to DR3, or DR6 (`vmcs::Soft`), so `run` does, in software,
//! through the processor's `SoftSwitch`, which enters the guest (`soft`). The transitions switch the
//! registers that have guest-state fields: the guest finds in each what the shadow holds, and the
//! shadow that `run` reads back holds what the guest left (`fields`, T6). For that, hv reads the VMCS
//! as the exit left it, by a token that the entry gives (`exited::Exited`).

use core::sync::atomic::AtomicU32;

use hv_hwspec::regs::Reg;
use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::Segment;
use hv_intrinsics::hardware::machine::Core;
#[cfg(verus_keep_ghost)]
use hv_intrinsics::hardware::machine::{entry_ready, interrupts_ready};
#[cfg(verus_keep_ghost)]
use hv_intrinsics::vmx;
use hv_intrinsics::vmx::{Entry, Gprs, Switch, VmFail};
use hv_intrinsics::{cr, dr, hardware};
#[cfg(verus_keep_ghost)]
use hv_virt::block::spec::IA32_XSS;
use hv_virt::flush::Refreshed;
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_virt::held::keeps;
use vstd::prelude::*;

use crate::caps::Caps;
use crate::cpu::Hold;
use crate::filter::Filter;
#[cfg(verus_keep_ghost)]
use crate::vmcs::spec::ept_pointer;
use crate::vmcs::{Vmcs, field};

mod exited;
#[cfg(verus_keep_ghost)]
pub mod fields;
#[cfg(verus_keep_ghost)]
mod proofs;
mod record;
mod soft;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use exited::Exited;
use record::{Written, write_fields};
use soft::RegFile;
#[cfg(verus_keep_ghost)]
pub(crate) use soft::proofs::lemma_put_back;
#[cfg(verus_keep_ghost)]
pub use soft::proofs::{lemma_loaded, lemma_own_again, lemma_own_elsewhere};
#[cfg(verus_keep_ghost)]
pub use soft::spec as soft_spec;
pub use soft::{Run, SoftSwitch};

verus! {

/// The soft registers of the processor that runs this code, and its VM entries, through
/// hv-intrinsics. Trusted (docs/TRUSTED.md): its ghost state says what the processor holds, and what
/// each guest found in its registers and left there.
pub struct CpuRegFile {
    #[allow(dead_code)]
    held: Ghost<spec_fn(Reg) -> int>,
    #[allow(dead_code)]
    dr6: Ghost<spec_fn(u64) -> u64>,
    #[allow(dead_code)]
    runs: Ghost<Seq<Run>>,
}

impl CpuRegFile {
    /// The soft registers of this processor, whatever it holds in them.
    ///
    /// # Safety
    ///
    /// From its first use to its last, hv uses this one on this processor alone, and nothing else of
    /// hv's writes CR2, DR0 to DR3, or DR6 there, or enters a guest there.
    pub const unsafe fn new() -> Self {
        CpuRegFile { held: Ghost(arbitrary()), dr6: Ghost(arbitrary()), runs: Ghost(arbitrary()) }
    }
}

impl RegFile for CpuRegFile {
    closed spec fn held(&self, r: Reg) -> int {
        (self.held@)(r)
    }

    closed spec fn dr6(&self, v: u64) -> u64 {
        (self.dr6@)(v)
    }

    closed spec fn runs(&self) -> Seq<Run> {
        self.runs@
    }

    type Hold = Hold;

    closed spec fn ready(hold: &Hold, child: bool, filter: Filter) -> bool {
        &&& entry_ready(hold.core.written())
        &&& interrupts_ready(hold.core.written(), child, filter.icr_word())
    }

    closed spec fn kept(old: &Hold, new: &Hold) -> bool {
        new.index == old.index
    }

    #[verifier::external_body]
    fn read(&mut self, r: Reg) -> u64 {
        match r {
            Reg::Dr(6) => dr::read_dr6(),
            Reg::Dr(n) => dr::read_dr(n),
            _ => cr::read_cr2(),
        }
    }

    #[verifier::external_body]
    fn write(&mut self, r: Reg, v: u64) {
        match r {
            Reg::Dr(6) => hardware::write_dr6(v),
            Reg::Dr(n) => hardware::write_dr(n, v),
            _ => hardware::write_cr2(v),
        }
    }

    #[verifier::external_body]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    unsafe fn enter_checked(
        &mut self,
        hold: &mut Hold,
        launched: bool,
        gprs: &mut Gprs,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        _caps: &Caps,
        filter: &Filter,
        Tracked(prepared): Tracked<Prepared<'_>>,
        _held: &mut Tracked<Held>,
    ) -> (Result<Entry, VmFail>, Tracked<Option<Exited>>) {
        let (child, icr) = (Ghost(prepared.child), Ghost(filter.icr_word()));
        // SAFETY: as the caller guarantees, and the hold's VMCS holds the controls that the entry
        // needs written, as the caller's `ready` says, which `Core`'s entries require. They are
        // `prepared.vmcs`'s (`Prepared::ok`). If the EPT that they name is one of hv's children's,
        // `child` is true, as `run`'s caller guarantees. With MSR bitmaps, they name `filter`'s
        // (`named_by`), which memory holds where the processor reads it (`Filter::msr_in_memory`),
        // in frames that hv labels as its guests' filters (`Labels`), so the word for the guest's
        // writes of the x2APIC ICR holds `icr`.
        let e = unsafe {
            if launched {
                hold.core.vmresume(gprs, gate, switch, child, icr)
            } else {
                hold.core.vmlaunch(gprs, gate, switch, child, icr)
            }
        };
        (e, Tracked::assume_new())
    }
}

/// Why `run` didn't run the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotRun {
    /// The shadow fails the VM-entry checks (T8), or its controls use a VMCS field that `run`
    /// doesn't write (`fields_written`).
    Invalid,
    /// A VMX instruction failed.
    Failed(VmFail),
    /// The CPU's gate kept hv from entering the guest: hv has work for the CPU first.
    Gated,
}

/// What a VM exit reports (§30.2).
#[derive(Clone, Copy, Debug)]
pub struct Exit {
    /// The basic exit reason in bits 15:0, and bit 31 for a failed VM entry.
    pub reason: u32,
    pub qualification: u64,
    pub instruction_length: u32,
    pub interruption_info: u32,
    pub interruption_error_code: u32,
    pub idt_vectoring_info: u32,
    pub idt_vectoring_error_code: u32,
    pub guest_physical: u64,
    /// The guest-linear address, where the exit qualification says that it's valid (§30.2.1).
    pub guest_linear: u64,
}

/// Whether IDT-vectoring information `info` reports that the exit interrupted an NMI's delivery:
/// it's valid (bit 31), with interruption type NMI (2, bits 10:8) (§30.2.4).
pub open spec fn nmi_cut_short(info: u32) -> bool {
    info & 0x8000_0000 != 0 && (info >> 8) & 7 == 2
}

/// The VM-instruction error number of the current VMCS of the processor whose hold on the hardware
/// is `core`, after a VMfailValid (§33.4).
pub fn instruction_error(core: &Core) -> Result<u64, VmFail> {
    core.vmread(field::INSTRUCTION_ERROR)
}

/// The VM-exit instruction information of the current VMCS of the processor whose hold on the
/// hardware is `core` (§30.2.5), which `run` doesn't read: only the log of an unsupported exit
/// needs it (`processor::refused`).
pub fn instruction_info(core: &Core) -> Result<u64, VmFail> {
    core.vmread(field::EXIT_INSTRUCTION_INFO)
}

/// One VM entry as hv prepared it (`run`), which the entry uses up: the record of hv's writes to the
/// current VMCS, with the CPU's check of the tables that the guest runs on; the processor's
/// capabilities; the VMCS's shadow; whether its guest is a child's; and what the trampoline does
/// around the guest's run. What an entry asks of them is `Prepared::ok`.
pub tracked struct Prepared<'a> {
    pub writes: Written<'a>,
    pub ghost caps: VmxCaps,
    pub ghost vmcs: Vmcs,
    pub ghost child: bool,
    pub ghost switch: Switch,
}

/// Whether controls `c` use only VMCS fields that `write_fields` writes (`spec::fields_written`).
fn fields_written(c: &VmcsControls) -> (r: bool)
    ensures
        r == spec::fields_written(*c),
{
    c.pin & 0x40 == 0 && c.cr3_target_count == 0 && c.proc2 & 0x400 == 0
}

/// Where the child of hv's child smoke test spins for hv to refuse what an exit saved there: in that
/// test's builds, `read_field` gives it a halted activity state.
#[cfg(feature = "test-child")]
pub const SMOKE_HALT: u64 = 0x15a;

/// Reads the field of the current VMCS of the processor whose hold on the hardware is `core` whose
/// encoding is `encoding`, as the last VM exit left it, which `x` says. Trusted (docs/TRUSTED.md).
#[verifier::external_body]
fn read_field(core: &Core, encoding: u32, Tracked(x): Tracked<&Exited>) -> (r: Result<u64, VmFail>)
    ensures
        r matches Ok(v) ==> v == x.fields()[encoding] && vmx::gave(encoding, v),
{
    // The child smoke test's builds only: no processor saves a halted child, whose HLT exits.
    #[cfg(feature = "test-child")]
    if encoding == field::GUEST_ACTIVITY && core.vmread(field::GUEST_RIP) == Ok(SMOKE_HALT) {
        return Ok(1);
    }
    core.vmread(encoding)
}

/// Reads the field of 32 bits of the current VMCS whose encoding is `encoding` (`read_field`).
fn read32(core: &Core, encoding: u32, Tracked(x): Tracked<&Exited>) -> (r: Result<u32, VmFail>)
    ensures
        r matches Ok(v) ==> v == x.fields()[encoding] as u32 && spec::gave32(encoding, v),
{
    let v = read_field(core, encoding, Tracked(x))?;
    Ok(v as u32)
}

/// Reads the field of 16 bits of the current VMCS whose encoding is `encoding` (`read_field`).
fn read16(core: &Core, encoding: u32, Tracked(x): Tracked<&Exited>) -> (r: Result<u16, VmFail>)
    ensures
        r matches Ok(v) ==> v == x.fields()[encoding] as u16 && spec::gave16(encoding, v),
{
    let v = read_field(core, encoding, Tracked(x))?;
    Ok(v as u16)
}

/// Reads guest segment register `index`, in `field`'s order, from the current VMCS.
fn read_segment(core: &Core, index: u32, Tracked(x): Tracked<&Exited>) -> (r: Result<
    Segment,
    VmFail,
>)
    requires
        index < 8,
    ensures
        r matches Ok(s) ==> s == spec::segment(x.fields(), index) && spec::segment_read(index, s),
{
    Ok(
        Segment {
            selector: read16(core, field::GUEST_ES_SELECTOR + 2 * index, Tracked(x))?,
            base: read_field(core, field::GUEST_ES_BASE + 2 * index, Tracked(x))?,
            limit: read32(core, field::GUEST_ES_LIMIT + 2 * index, Tracked(x))?,
            access_rights: read32(core, field::GUEST_ES_ACCESS_RIGHTS + 2 * index, Tracked(x))?,
        },
    )
}

/// Reads the guest state that a VM exit saved (§30.3) from the current VMCS into `v`, each field
/// from its own (`spec::read_guest`), as the exit left it (`fields::read_from`).
fn read_guest(core: &Core, v: &mut Vmcs, Tracked(x): Tracked<&Exited>) -> (r: Result<(), VmFail>)
    ensures
        spec::kept(*old(v), *final(v)),
        *final(v) == (Vmcs { checked: final(v).checked, unchecked: final(v).unchecked, ..*old(v) }),
        r is Ok ==> spec::read_guest(*final(v)) && fields::read_from(x.fields(), *final(v)),
{
    proof {
        reveal(spec::guest_read);
    }
    v.checked.guest.cr0 = read_field(core, field::GUEST_CR0, Tracked(x))?;
    v.checked.guest.cr3 = read_field(core, field::GUEST_CR3, Tracked(x))?;
    v.checked.guest.cr4 = read_field(core, field::GUEST_CR4, Tracked(x))?;
    v.checked.guest.dr7 = read_field(core, field::GUEST_DR7, Tracked(x))?;
    v.unchecked.rsp = read_field(core, field::GUEST_RSP, Tracked(x))?;
    v.checked.guest.rip = read_field(core, field::GUEST_RIP, Tracked(x))?;
    v.checked.guest.rflags = read_field(core, field::GUEST_RFLAGS, Tracked(x))?;
    v.checked.guest.es = read_segment(core, 0, Tracked(x))?;
    v.checked.guest.cs = read_segment(core, 1, Tracked(x))?;
    v.checked.guest.ss = read_segment(core, 2, Tracked(x))?;
    v.checked.guest.ds = read_segment(core, 3, Tracked(x))?;
    v.checked.guest.fs = read_segment(core, 4, Tracked(x))?;
    v.checked.guest.gs = read_segment(core, 5, Tracked(x))?;
    v.checked.guest.ldtr = read_segment(core, 6, Tracked(x))?;
    v.checked.guest.tr = read_segment(core, 7, Tracked(x))?;
    v.checked.guest.gdtr_base = read_field(core, field::GUEST_GDTR_BASE, Tracked(x))?;
    v.checked.guest.gdtr_limit = read32(core, field::GUEST_GDTR_LIMIT, Tracked(x))?;
    v.checked.guest.idtr_base = read_field(core, field::GUEST_IDTR_BASE, Tracked(x))?;
    v.checked.guest.idtr_limit = read32(core, field::GUEST_IDTR_LIMIT, Tracked(x))?;
    v.checked.guest.debugctl = read_field(core, field::GUEST_DEBUGCTL, Tracked(x))?;
    v.unchecked.guest_sysenter_cs = read32(core, field::GUEST_SYSENTER_CS, Tracked(x))?;
    v.checked.guest.sysenter_esp = read_field(core, field::GUEST_SYSENTER_ESP, Tracked(x))?;
    v.checked.guest.sysenter_eip = read_field(core, field::GUEST_SYSENTER_EIP, Tracked(x))?;
    v.checked.guest.pat = read_field(core, field::GUEST_PAT, Tracked(x))?;
    v.checked.guest.efer = read_field(core, field::GUEST_EFER, Tracked(x))?;
    v.checked.guest.activity = read32(core, field::GUEST_ACTIVITY, Tracked(x))?;
    v.checked.guest.interruptibility = read32(core, field::GUEST_INTERRUPTIBILITY, Tracked(x))?;
    v.checked.guest.pending_debug = read_field(core, field::GUEST_PENDING_DEBUG, Tracked(x))?;
    v.checked.guest.pdpte0 = read_field(core, field::GUEST_PDPTE0, Tracked(x))?;
    v.checked.guest.pdpte1 = read_field(core, field::GUEST_PDPTE1, Tracked(x))?;
    v.checked.guest.pdpte2 = read_field(core, field::GUEST_PDPTE2, Tracked(x))?;
    v.checked.guest.pdpte3 = read_field(core, field::GUEST_PDPTE3, Tracked(x))?;
    Ok(())
}

/// Reads what the last VM exit reported from the current VMCS, each field from its own
/// (`spec::read`), as the exit left it (`spec::exit_in`).
fn read_exit(core: &Core, Tracked(x): Tracked<&Exited>) -> (r: Result<Exit, VmFail>)
    ensures
        r matches Ok(e) ==> spec::read(e) && e == spec::exit_in(x.fields()),
{
    Ok(
        Exit {
            reason: read32(core, field::EXIT_REASON, Tracked(x))?,
            qualification: read_field(core, field::EXIT_QUALIFICATION, Tracked(x))?,
            instruction_length: read32(core, field::EXIT_INSTRUCTION_LENGTH, Tracked(x))?,
            interruption_info: read32(core, field::EXIT_INTERRUPTION_INFO, Tracked(x))?,
            interruption_error_code: read32(core, field::EXIT_INTERRUPTION_ERROR_CODE, Tracked(x))?,
            idt_vectoring_info: read32(core, field::IDT_VECTORING_INFO, Tracked(x))?,
            idt_vectoring_error_code: read32(core, field::IDT_VECTORING_ERROR_CODE, Tracked(x))?,
            guest_physical: read_field(core, field::GUEST_PHYSICAL_ADDRESS, Tracked(x))?,
            guest_linear: read_field(core, field::GUEST_LINEAR_ADDRESS, Tracked(x))?,
        },
    )
}

/// Puts back the bits of CR0 and CR4 that hv owns (`cr0_mask`, `cr4_mask`) as they were before
/// the entry, `cr0` and `cr4`, in the guest state that an exit saved. The guest can't change them:
/// a MOV to CR0 or CR4, CLTS, or LMSW that would change what the guest reads for one exits, and one
/// that doesn't leaves it. VM entry doesn't load CR0's ET, NW, CD, and reserved bits from the field,
/// though (SDM Vol. 3C §29.3.2.1), so the CR0 that the exit saved can differ from the field in those.
fn keep_owned(vmcs: &mut Vmcs, cr0: u64, cr4: u64)
    ensures
        *final(vmcs) == (Vmcs {
            checked: crate::vmcs::Checked {
                guest: hv_hwspec::vmx::guest::VmcsGuest {
                    cr0: final(vmcs).checked.guest.cr0,
                    cr4: final(vmcs).checked.guest.cr4,
                    ..old(vmcs).checked.guest
                },
                ..old(vmcs).checked
            },
            ..*old(vmcs)
        }),
        final(vmcs).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask == cr0 & old(
            vmcs,
        ).unchecked.cr0_mask,
        final(vmcs).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask == cr4 & old(
            vmcs,
        ).unchecked.cr4_mask,
        final(vmcs).checked.guest.cr0 & !old(vmcs).unchecked.cr0_mask == old(vmcs).checked.guest.cr0
            & !old(vmcs).unchecked.cr0_mask,
        final(vmcs).checked.guest.cr4 & !old(vmcs).unchecked.cr4_mask == old(vmcs).checked.guest.cr4
            & !old(vmcs).unchecked.cr4_mask,
{
    let (m0, m4) = (vmcs.unchecked.cr0_mask, vmcs.unchecked.cr4_mask);
    let (saved0, saved4) = (vmcs.checked.guest.cr0, vmcs.checked.guest.cr4);
    vmcs.checked.guest.cr0 = (saved0 & !m0) | (cr0 & m0);
    vmcs.checked.guest.cr4 = (saved4 & !m4) | (cr4 & m4);
    proof {
        assert(((saved0 & !m0) | (cr0 & m0)) & m0 == cr0 & m0) by (bit_vector);
        assert(((saved4 & !m4) | (cr4 & m4)) & m4 == cr4 & m4) by (bit_vector);
        assert(((saved0 & !m0) | (cr0 & m0)) & !m0 == saved0 & !m0) by (bit_vector);
        assert(((saved4 & !m4) | (cr4 & m4)) & !m4 == saved4 & !m4) by (bit_vector);
    }
}

/// Writes `vmcs` to the current VMCS and enters its guest, with VMLAUNCH while it's clear and
/// VMRESUME while it's launched, if it passes the VM-entry checks, its controls use only the
/// fields that `run` writes, and `gate` holds 0 at the entry (`None` for no gate,
/// `hardware::vmlaunch`), and with the mitigations that `switch` turns on; then returns the
/// guest's next exit, with the guest's state read back into `vmcs` and, with `switch.spec_ctrl`,
/// its IA32_SPEC_CTRL in `switch.guest_spec_ctrl`. A VM entry that fails after the checks leaves
/// the launch state as it was (§29.8).
///
/// The shadow's controls stay as the caller set them, since `run` writes them all again before
/// the next entry. A VM exit also updates two VM-entry controls in the VMCS (§30.2): it clears the
/// valid bit of the VM-entry interruption information, and it stores IA32_EFER.LMA in "IA-32e
/// mode guest" (IA32_VMX_MISC[5], which discovery requires). So before the next `run`, the caller
/// clears an event that it injected, or the entry injects it again, and sets "IA-32e mode guest"
/// from the guest's IA32_EFER.LMA, which the check holds to it with "load IA32_EFER" (§29.3.1.1).
///
/// An exit that interrupts an NMI's delivery (`nmi_cut_short`) leaves the blocking by NMI that the
/// delivery set, though no handler runs: `run` drops it from the state that it reads back, so that
/// the NMI can be injected again, which VM entry refuses under blocking by NMI (§29.3.1.5).
///
/// `run` also switches the guest's soft registers through `soft`, the processor's: it loads a
/// child's (`child`) before the entry and saves them after the guest ran, and for the root, it
/// loads the ones that hv set since the root last ran, after the root's own come back from a
/// child's (module docs). A gated entry leaves the soft registers in `vmcs` as they were.
///
/// The VMX instructions go through `hold`, the processor's hold on the hardware, which keeps hv's
/// index of the processor.
///
/// `check` is the CPU's check that what it caches under the root that the shadow's EPT pointer
/// names is current (T4). A run uses it up, whether or not the guest ran. `held` says what the
/// processor holds in the registers that hv switches itself, which the guest finds, and then what
/// it left. That's what it found in XCR0, and in IA32_XSS where the shadow's controls make its
/// writes of that MSR exit, with the MSR bitmap of `filter`, the guest's
/// (`soft_spec::writes_exit`).
///
/// The shadow's controls make the guest's NMIs exit, and its physical interrupts too if it's a
/// child's (`spec::interrupts_exit`), and they name `filter`'s bitmaps, whose MSR bitmap makes the
/// guest's writes of the x2APIC ICR exit, as every filter's does (`Filter::inv`). So the interrupts
/// that aren't the guest's don't reach it, and it sends none but through hv, as each entry requires
/// (T5, `hardware::machine::interrupts_ready`).
///
/// # Safety
///
/// `vmcs` is this processor's current VMCS (`Processor::load`), its host state is this processor's
/// (`cpu::host_state`), so that the exit resumes hv, and its EPT and bitmaps give the guest only
/// what it may use. If its EPT is one of hv's children's (`hardware::isolation::Labels`), `child`
/// is true. The processor supports what `switch` turns on (`hardware::vmlaunch`). `soft` is this
/// processor's.
#[allow(clippy::too_many_arguments, reason = "the entry's, what it uses up, and the processor's token")]
pub unsafe fn run(
    caps: &Caps,
    hold: &mut Hold,
    vmcs: &mut Vmcs,
    filter: &Filter,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    soft: &mut SoftSwitch<CpuRegFile>,
    child: bool,
    Tracked(check): Tracked<Refreshed<'_>>,
    held: &mut Tracked<Held>,
) -> (r: Result<Exit, NotRun>)
    requires
        old(vmcs).checked.controls.eptp == ept_pointer(check.root()),
        spec::interrupts_exit(old(vmcs).checked.controls, child),
        filter.named_by(old(vmcs).checked.controls),
    ensures
        final(hold).spec_index() == old(hold).spec_index(),
        spec::kept(*old(vmcs), *final(vmcs)),
        r is Ok ==> hv_hwspec::vmx::entry::vm_entry_checks_pass(
            caps@,
            old(vmcs).checked,
            old(vmcs).launched,
            old(vmcs).launched,
        ),
        r matches Err(NotRun::Invalid) ==> !(hv_hwspec::vmx::entry::vm_entry_checks_pass(
            caps@,
            old(vmcs).checked,
            old(vmcs).launched,
            old(vmcs).launched,
        ) && spec::fields_written(old(vmcs).checked.controls)),
        r matches Err(NotRun::Gated) ==> *final(vmcs) == (Vmcs { soft_set: 0, ..*old(vmcs) }),
        // T6 for the soft and general registers: a guest that ran found its own, and what it left
        // is due to it next (`soft_spec::due`), and to one that didn't run, the same is still due.
        soft_spec::switched(
            r,
            *old(soft),
            soft_spec::own(*old(vmcs), child),
            *final(soft),
            soft_spec::own(*final(vmcs), child),
        ),
        // And for the ones that hv switches itself: it found what the processor held there, and the
        // processor holds what it left (`held::software`).
        r is Ok ==> soft_spec::passed_on(final(soft).runs().last(), old(held)@, final(held)@),
        r is Ok ==> keeps(
            old(held)@,
            final(held)@,
            soft_spec::writes_exit(old(vmcs).checked.controls, *filter, IA32_XSS),
        ),
        r matches Err(e) ==> e is Failed || final(held)@ == old(held)@,
        // The guest leaves the CR0 and CR4 bits that hv owns.
        r is Ok ==> final(vmcs).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask == old(
            vmcs,
        ).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask,
        r is Ok ==> final(vmcs).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask == old(
            vmcs,
        ).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask,
        r matches Ok(exit) && nmi_cut_short(exit.idt_vectoring_info)
            ==> final(vmcs).checked.guest.interruptibility & 8 == 0,
        // The guest ran with this shadow and this switch, by the processor's record (T3, T6).
        r is Ok ==> soft_spec::ran_as(
            final(soft).runs().last(),
            *old(vmcs),
            child,
            *old(switch),
            *final(switch),
        ),
        // T6 for the registers that the VM transitions switch: the guest found what the shadow held,
        // and the shadow now holds what it left, but for the bits of CR0 and CR4 that hv owns. It
        // holds the rest of the guest state that this run's exit saved, too, and the exit is what
        // the VMCS reported then (#3027).
        r is Ok ==> fields::ran(final(soft).runs().last(), *old(vmcs), *final(vmcs)),
        r matches Ok(exit) ==> exit == spec::exit_in(final(soft).runs().last().saved),
        // The exit and the guest state are what VMREAD gave, each from its own field.
        r matches Ok(exit) ==> spec::read(exit) && spec::read_back(*final(vmcs), exit),
        // VMLAUNCH makes the VMCS launched, unless the entry fails (§29.8).
        r matches Ok(exit) ==> final(vmcs).launched == (old(vmcs).launched || exit.reason
            & 0x8000_0000 == 0),
{
    proof {
        reveal(soft_spec::switched);
        soft::proofs::lemma_waits(*soft, soft_spec::own(*vmcs, child));
    }
    if !vmcs.check(caps) || !fields_written(&vmcs.checked.controls) {
        return Err(NotRun::Invalid);
    }
    let (cr0, cr4) = (vmcs.checked.guest.cr0, vmcs.checked.guest.cr4);
    // SAFETY: the caller guarantees that the VMCS is current, returns its exits to hv, and confines
    // the guest, and that `child` is true if its EPT is a child's; the check above guarantees that
    // the entry passes the modeled checks.
    let (entered, Tracked(exited)) = unsafe {
        let written = match write_fields(hold, vmcs, Tracked(check)) {
            Ok(written) => written,
            Err(failed) => return Err(NotRun::Failed(failed)),
        };
        let Tracked(writes) = written;
        let tracked prepared = Prepared {
            writes,
            caps: caps@,
            vmcs: *vmcs,
            child,
            switch: *switch,
        };
        proof {
            proofs::lemma_prepared(prepared);
            use_type_invariant(filter);
            crate::filter::proofs::lemma_icr_word(filter.msr@);
            reveal(spec::interrupts_exit);
        }
        soft.enter_checked(hold, vmcs, child, gate, switch, caps, filter, Tracked(prepared), held)
    };
    match entered {
        Ok(Entry::Exited) => {},
        Ok(Entry::Gated) => return Err(NotRun::Gated),
        Err(failed) => return Err(NotRun::Failed(failed)),
    }
    let tracked x = exited.tracked_unwrap();
    let exit = match read_exit(&hold.core, Tracked(&x)) {
        Ok(exit) => exit,
        Err(failed) => return Err(NotRun::Failed(failed)),
    };
    if exit.reason & 0x8000_0000 == 0 {
        vmcs.launched = true;
    }
    if let Err(failed) = read_guest(&hold.core, vmcs, Tracked(&x)) {
        return Err(NotRun::Failed(failed));
    }
    let ghost read = *vmcs;
    keep_owned(vmcs, cr0, cr4);
    if exit.idt_vectoring_info & 0x8000_0000 != 0 && (exit.idt_vectoring_info >> 8) & 7 == 2 {
        let intr = vmcs.checked.guest.interruptibility;
        vmcs.checked.guest.interruptibility = intr & !8;
        proof {
            assert(intr & !8u32 & 8 == 0) by (bit_vector);
        }
    }
    proof {
        proofs::lemma_read_back(read, *vmcs, exit);
        fields::lemma_ran(soft.runs().last(), *old(vmcs), x.fields(), read, *vmcs);
    }
    Ok(exit)
}

} // verus!
