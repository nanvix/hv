// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI at the root's vCPUs, which are hv-level signals on every platform. hv's ICR
//! emulation latches them for the target CPU, and that CPU applies them to its root vCPU's
//! control block at its next safe point: after an NMI exit, before each entry of the root vCPU,
//! and while it parks. `window` proves that the CPU never runs a guest, its root vCPU or a child's
//! VP, while it holds a signal whose kick it acked, with a gate that each sender sets and a
//! restartable entry window that checks it.
//!
//! INIT resets an application processor's vCPU to the architectural INIT state, in which it
//! waits for a SIPI: its CPU parks in hv and never enters it, so hv relies on no wait-for-SIPI
//! activity state. A SIPI starts a vCPU that waits for one, in real mode at the vector's page,
//! and is lost on any other, as on hardware, which Linux's second SIPI relies on. INIT at the
//! bootstrap processor's vCPU would restart it at the firmware's reset vector, which hv can't
//! run for the root, so hv resets the platform instead, as for a root triple fault.
//!
//! The INIT state is SDM Vol. 3A Table 12-1's, as hv-hwspec's `init` models it, in the root's
//! control registers (`hv_partition::root::cr`): the root runs with CR0.NE set on every backend,
//! and sees it set, and with the CR4 bits that its backend fixes (`ControlBlock::fixed`): VMXE
//! under VMX, which the root reads through a read shadow of 0, and none under SVM. Under SVM, CS's
//! attributes after INIT and a SIPI are 9BH, an accessed execute/read code segment, rather than
//! the 93H that INIT leaves, since the SVM backend's entry checks refuse a data-type CS in real
//! mode (docs/architecture/svm-control-blocks.md); hv emulates INIT and SIPI, so its glue picks
//! them (`Init`). INIT also resets state outside the control block, such as the local APIC, which
//! the root drives itself, so `apply` resets that through a `Local`. And it clears MPX's state,
//! which a control block doesn't hold, but the root's CPUID view hides MPX, so the root never has
//! any.
//!
//! A stage B child's INIT and SIPI latch at its APIC side, and its dispatch applies them to its
//! record (`child`) through SetVpRegisters' register writes rather than `apply`, since hv keeps a
//! child's CR0 and CR4 bits that it owns in their shadows, and its delivery to redo in its record.

use vstd::prelude::*;

use hv_partition::root::cr::{actual_cr0, actual_cr4};
use hv_virt::block::ControlBlock;
use hv_virt::event::Plan;
use hv_virt::guest::{Activity, Reg, Segment};
use hv_virt::signal::ApSignal;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
pub mod window;

pub mod child;
pub mod latch;

#[cfg(verus_only)]
use spec::*;

verus! {

/// CR0.NW and CR0.CD (bits 29 and 30), which INIT keeps.
pub const CR0_CACHE: u64 = 0x6000_0000;

/// The attributes of CS, SS, DS, ES, FS, and GS after INIT: present, read/write, accessed (data
/// type 3, S = 1, DPL 0).
pub const SEGMENT_ATTRIBUTES: u64 = 0x93;

/// The attributes of LDTR and TR after INIT, whose types the SDM leaves open: a present LDT, and a
/// present busy 32-bit TSS, which VM entry accepts outside IA-32e mode. A 16-bit TSS wouldn't do:
/// activating IA-32e mode with one in TR raises #GP (SDM Vol. 3A §12.8.5), and Linux's AP
/// trampoline enters long mode without loading TR.
pub const LDTR_ATTRIBUTES: u64 = 0x82;

pub const TR_ATTRIBUTES: u64 = 0x8b;

/// The attributes of CS after INIT and a SIPI under SVM: present, execute/read, accessed (code
/// type 11, S = 1, DPL 0), as hv-virt's `real_mode` allows and as `CreateVp` gives them.
pub const CODE_ATTRIBUTES: u64 = 0x9b;

/// What INIT and a SIPI leave in a root vCPU besides the architectural state, which its backend
/// decides: the CR4 bits that the backend fixes (`ControlBlock::fixed`'s `cr4`), and CS's
/// attributes, which hv's glue picks, 93H under VMX, as INIT leaves them, and 9BH under SVM
/// (`CODE_ATTRIBUTES`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Init {
    pub cr4: u64,
    pub cs: u64,
}

/// The INIT and SIPI signals that a root vCPU got since its CPU last applied them, summarized
/// by their effect: whether an INIT came, and the vector of the first SIPI after the last INIT
/// (or of the first SIPI, if no INIT came).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pending {
    pub init: bool,
    pub sipi: Option<u8>,
}

/// What a CPU does once it has applied the signals to its root vCPU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// hv enters the vCPU.
    Enter,
    /// The vCPU waits for a SIPI: the CPU parks in hv.
    Park,
    /// INIT reached the BSP's vCPU: hv resets the platform.
    Reset,
}

/// A root vCPU's state outside its control block that INIT resets: the local APIC of the CPU
/// that the vCPU runs on, which the root drives itself, since hv intercepts only its ICR, and
/// what hv keeps beside the block, such as a virtual NMI that it has yet to re-inject.
pub trait Local {
    /// How many times `init` ran.
    spec fn inits(&self) -> nat;

    /// Resets that state as INIT does. The APIC gets its INIT state, except for what software
    /// can't reset (SDM Vol. 3A §13.4.7, §13.12.5.1): TPR, and so CR8, 0; every LVT entry
    /// masked; the timer stopped, with divide configuration 0; the ISR emptied by EOIs; and the
    /// spurious-interrupt vector register FFH, which disables the APIC. Its ID and x2APIC mode
    /// stay, as on hardware, and so do the IRR and TMR, which software can't clear.
    fn init(&mut self)
        ensures
            final(self).inits() == old(self).inits() + 1,
    ;
}

impl Pending {
    /// No signals.
    pub const NONE: Pending = Pending { init: false, sipi: None };

    /// The signals `self` followed by `s`. An INIT makes everything before it moot, and a SIPI
    /// after another one is lost: the first one started the vCPU or found it running.
    pub open spec fn spec_then(self, s: ApSignal) -> Pending {
        match s {
            ApSignal::Init => Pending { init: true, sipi: None },
            ApSignal::Sipi { vector } => if self.sipi is None {
                Pending { sipi: Some(vector), ..self }
            } else {
                self
            },
        }
    }

    #[verifier::when_used_as_spec(spec_then)]
    pub fn then(self, s: ApSignal) -> (r: Pending)
        ensures
            r == self.then(s),
    {
        match s {
            ApSignal::Init => Pending { init: true, sipi: None },
            ApSignal::Sipi { vector } => match self.sipi {
                None => Pending { sipi: Some(vector), ..self },
                Some(_) => self,
            },
        }
    }
}

/// Applies the signals `p` to `block`, the control block of the root vCPU of a CPU whose
/// signature (CPUID.01H:EAX) is `signature`, and that is the BSP if `bsp`, and to `local`, the
/// rest of the vCPU's state. INIT and a SIPI leave `cs` in CS's attributes: `SEGMENT_ATTRIBUTES`
/// under VMX, and `CODE_ATTRIBUTES` under SVM.
pub fn apply<B: ControlBlock, L: Local>(
    block: &mut B,
    local: &mut L,
    bsp: bool,
    p: Pending,
    signature: u32,
    cs: u64,
) -> (next: Next)
    requires
        cs == SEGMENT_ATTRIBUTES || cs == CODE_ATTRIBUTES,
    ensures
        next == spec::next(
            old(block).guest(),
            bsp,
            p,
            signature,
            Init { cr4: B::spec_fixed().cr4, cs },
        ),
        final(block).guest() == if bsp && p.init {
            old(block).guest()
        } else {
            applied(old(block).guest(), p, signature, Init { cr4: B::spec_fixed().cr4, cs })
        },
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        final(local).inits() == old(local).inits() + if p.init && !bsp {
            1nat
        } else {
            0nat
        },
{
    if bsp && p.init {
        return Next::Reset;
    }
    let i = Init { cr4: B::fixed().cr4, cs };
    if p.init {
        reset(block, signature, i);
        local.init();
    }
    if let Some(vector) = p.sipi {
        start(block, vector, i);
    }
    match block.activity() {
        Activity::WaitForSipi => Next::Park,
        _ => Next::Enter,
    }
}

/// Resets the vCPU to the architectural INIT state (SDM Vol. 3A Table 12-1), in which it waits
/// for a SIPI. INIT also discards an event in delivery, the pending debug exceptions, and the
/// blocking by STI, MOV SS, and NMI.
fn reset<B: ControlBlock>(block: &mut B, signature: u32, i: Init)
    requires
        i.cs == SEGMENT_ATTRIBUTES || i.cs == CODE_ATTRIBUTES,
    ensures
        final(block).guest() == after_init(old(block).guest(), signature, i),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    reset_gprs(block, signature);
    reset_control(block, i);
    reset_segments(block, i);
    block.set_activity(Activity::WaitForSipi);
    block.set_blocking(false, false);
    block.set_plan(Plan { inject: None, interrupt_window: false, nmi_window: false });
}

fn reset_gprs<B: ControlBlock>(block: &mut B, signature: u32)
    ensures
        final(block).guest() == init_gprs(old(block).guest(), signature),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    block.set_reg(Reg::Gpr(0), 0);
    block.set_reg(Reg::Gpr(1), 0);
    block.set_reg(Reg::Gpr(2), signature as u64);
    block.set_reg(Reg::Gpr(3), 0);
    block.set_reg(Reg::Gpr(4), 0);
    block.set_reg(Reg::Gpr(5), 0);
    block.set_reg(Reg::Gpr(6), 0);
    block.set_reg(Reg::Gpr(7), 0);
    block.set_reg(Reg::Gpr(8), 0);
    block.set_reg(Reg::Gpr(9), 0);
    block.set_reg(Reg::Gpr(10), 0);
    block.set_reg(Reg::Gpr(11), 0);
    block.set_reg(Reg::Gpr(12), 0);
    block.set_reg(Reg::Gpr(13), 0);
    block.set_reg(Reg::Gpr(14), 0);
    block.set_reg(Reg::Gpr(15), 0);
}

fn reset_control<B: ControlBlock>(block: &mut B, i: Init)
    ensures
        final(block).guest() == init_control(old(block).guest(), i),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let cr0 = block.reg(Reg::Cr0);
    block.set_reg(Reg::Rip, 0xfff0);
    block.set_reg(Reg::Rflags, 2);
    block.set_reg(Reg::Cr0, actual_cr0(0x10 | (cr0 & CR0_CACHE)));
    block.set_reg(Reg::Cr2, 0);
    block.set_reg(Reg::Cr3, 0);
    block.set_reg(Reg::Cr4, actual_cr4(0, i.cr4));
    block.set_reg(Reg::Dr(0), 0);
    block.set_reg(Reg::Dr(1), 0);
    block.set_reg(Reg::Dr(2), 0);
    block.set_reg(Reg::Dr(3), 0);
    block.set_reg(Reg::Dr6, 0xffff_0ff0);
    block.set_reg(Reg::Dr7, 0x400);
    block.set_reg(Reg::PendingDebug, 0);
    block.set_reg(Reg::Efer, 0);
}

fn reset_segments<B: ControlBlock>(block: &mut B, i: Init)
    requires
        i.cs == SEGMENT_ATTRIBUTES || i.cs == CODE_ATTRIBUTES,
    ensures
        final(block).guest() == init_segments(old(block).guest(), i),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    set_segment(block, Segment::Cs, 0xf000, 0xffff_0000, 0xffff, i.cs);
    set_segment(block, Segment::Ss, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    set_segment(block, Segment::Ds, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    set_segment(block, Segment::Es, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    set_segment(block, Segment::Fs, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    set_segment(block, Segment::Gs, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    set_segment(block, Segment::Ldtr, 0, 0, 0xffff, LDTR_ATTRIBUTES);
    set_segment(block, Segment::Tr, 0, 0, 0xffff, TR_ATTRIBUTES);
    block.set_reg(Reg::GdtrBase, 0);
    block.set_reg(Reg::GdtrLimit, 0xffff);
    block.set_reg(Reg::IdtrBase, 0);
    block.set_reg(Reg::IdtrLimit, 0xffff);
}

/// Starts a vCPU that waits for a SIPI with `vector` in real mode at physical address
/// `vector << 12`: CS selector `vector << 8`, CS base `vector << 12`, and IP 0, with CS's limit
/// and attributes as INIT leaves them (`i.cs`). A vCPU that doesn't wait for a SIPI ignores it.
fn start<B: ControlBlock>(block: &mut B, vector: u8, i: Init)
    requires
        i.cs == SEGMENT_ATTRIBUTES || i.cs == CODE_ATTRIBUTES,
    ensures
        final(block).guest() == after_sipi(old(block).guest(), vector, i),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    if let Activity::WaitForSipi = block.activity() {
        let page = vector as u64;
        proof {
            assert(page << 8u64 <= 0xffff) by (bit_vector)
                requires
                    page <= 0xff,
            ;
        }
        set_segment(block, Segment::Cs, page << 8u64, page << 12u64, 0xffff, i.cs);
        block.set_reg(Reg::Rip, 0);
        block.set_activity(Activity::Active);
    }
}

fn set_segment<B: ControlBlock>(
    block: &mut B,
    s: Segment,
    selector: u64,
    base: u64,
    limit: u64,
    attributes: u64,
)
    requires
        selector <= 0xffff,
        limit <= 0xffff_ffff,
        attributes <= 0xffff,
    ensures
        final(block).guest() == with_segment(
            old(block).guest(),
            s,
            selector,
            base,
            limit,
            attributes,
        ),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    block.set_reg(Reg::Selector(s), selector);
    block.set_reg(Reg::Base(s), base);
    block.set_reg(Reg::Limit(s), limit);
    block.set_reg(Reg::Attributes(s), attributes);
}

} // verus!
