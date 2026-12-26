// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's exits that hv completes in place (PLAN §9.4 `root-vmx`,
//! docs/architecture/root-partition.md), by the root's policies in `hv_partition::root`: CPUID,
//! MSR accesses, port I/O, XSETBV, CR0 writes that switch modes, CR4 writes, and the instructions
//! that `hv_partition::root::exits` decides. `handle` either completes the instruction, writing its
//! results and moving RIP past it, or leaves the root on it with an exception to raise, or hands
//! the exit to its caller: the hypercall, the ICR, the MTRRs, a platform reset, and the exits that
//! aren't the root's instructions (NMIs, INIT, windows, interrupts). `spec::step` says what it
//! does, as a function of the VP's guest state, the exit, the policies, and the CPU's answers.
//! The module forbids `unsafe`, which hv's MSR and port wrappers need: `Platform` is the only way
//! to either.

#![forbid(unsafe_code)]

use vstd::prelude::*;

use hv_hwspec::cr::CrState;
#[cfg(verus_keep_ghost)]
use hv_hwspec::cr::xsetbv_faults;
use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::cr::{self, CR0_PG, Cr0Write};
use hv_partition::root::exits::{self, Effect};
use hv_partition::root::{io, msr};
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::exit::{CrOp, Exit, ExitInfo};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Activity, Owned, Reg, Segment};
use hv_virt::reflect::RFLAGS_RF;

pub mod hvctl;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The CPU's own operations that the root's exits need, on the CPU that runs the root VP. Each one
/// that reaches an MSR or a port requires that the root's policy answers the access with that very
/// operation, so `handle` makes none that the policy refuses or drops. A precondition can't say
/// that a call happens: that hv makes the accesses that the policy passes, and runs WBINVD for the
/// root's INVD, isn't in `handle`'s contract. An exit makes at most one of these accesses, so no
/// operation says that it keeps `policy`.
pub trait Platform {
    /// The root's policies on this CPU: the ones that `handle` is given.
    spec fn policy(&self) -> Policy;

    /// The XCR0 states that the CPU supports (CPUID.(EAX=0DH,ECX=0):EDX:EAX).
    spec fn xcr0_supported(&self) -> u64;

    /// CPUID, with the root's XCR0 and IA32_XSS in place.
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Regs;

    /// WRMSR, which reports whether the CPU took the write, instead of raising #GP.
    fn write_msr(&mut self, msr: u32, value: u64) -> bool
        requires
            msr::spec::handle(
                msr,
                Some(value),
                old(self).policy().msr,
                old(self).policy().msr_config,
            ) == msr::Outcome::WriteMsr(value),
    ;

    /// RDMSR, which reports the value, or `None` where the CPU refuses the read, instead of
    /// raising #GP.
    fn read_msr(&mut self, msr: u32) -> Option<u64>
        requires
            msr::spec::handle(msr, None, old(self).policy().msr, old(self).policy().msr_config)
                == msr::Outcome::ReadMsr,
    ;

    /// XSETBV of XCR0, with a value that the CPU takes.
    fn xsetbv(&mut self, value: u64)
        requires
            !xsetbv_faults(0, value, old(self).xcr0_supported()),
    ;

    fn wbinvd(&mut self);

    /// IN of `size` bytes (1, 2, or 4) from `port`.
    fn port_in(&mut self, port: u16, size: u32) -> u32
        requires
            size == 1 || size == 2 || size == 4,
            io::spec::handle(port, size, None, false, old(self).policy().io)
                == io::Outcome::Forward,
    ;

    /// OUT of `size` bytes (1, 2, or 4) of `value` to `port`.
    fn port_out(&mut self, port: u16, size: u32, value: u32)
        requires
            size == 1 || size == 2 || size == 4,
            io::spec::handle(port, size, Some(value), false, old(self).policy().io)
                == io::Outcome::Forward,
    ;

    /// The root's access of `size` bytes at a configuration port, an IN if `write` is `None` and an
    /// OUT of `write` otherwise, that the port policy hands to hv's configuration lock
    /// (`io::Outcome::Config`): what `io::config` decides with CONFIG_ADDRESS as hv holds it. It
    /// returns the IN's value; the dispatcher ignores what it returns for an OUT.
    fn config_port(&mut self, port: u16, size: u32, write: Option<u32>) -> u32
        requires
            size == 1 || size == 2 || size == 4,
            io::spec::handle(port, size, write, false, old(self).policy().io)
                == io::Outcome::Config,
    ;

    /// The root's access of `size` bytes at the SMI command port, an OUT of AL, AX, or EAX if
    /// `write`, and otherwise an IN into it, which hv makes while every CPU that runs hv has its
    /// registers in memory, since the firmware's SMI handler may change any CPU's (T2, #3123). The
    /// handler finds the root's registers `regs` on the CPU that makes the access, and the function
    /// returns what it leaves there for the root.
    fn smi(&mut self, port: u16, size: u32, write: bool, regs: SmiRegs) -> SmiRegs
        requires
            size == 1 || size == 2 || size == 4,
            io::spec::handle(
                port,
                size,
                if write {
                    Some(spec::out_value(regs.gpr@[0], size))
                } else {
                    None
                },
                false,
                old(self).policy().io,
            ) == io::Outcome::Smi,
    ;
}

/// The root's registers at an access to the SMI command port, through which a command's caller and
/// the firmware's SMI handler talk: the general-purpose ones, as instructions number them, and
/// RFLAGS.CF. RSP's is unused: the CPU keeps hv's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmiRegs {
    pub gpr: [u64; 16],
    pub carry: bool,
}

/// The root's policies on one CPU.
pub struct Policy {
    pub cpuid: cpuid::Config,
    pub msr: msr::Env,
    /// What the root's MSR filter depends on besides the MSR: the vendor, whose table the policy
    /// follows, and whether hv switches IA32_SPEC_CTRL.
    pub msr_config: msr::Config,
    pub io: io::Config,
    /// The XCR0 states that the root's CPUID view reports: its CPUID.(EAX=0DH,ECX=0):EDX:EAX.
    pub xcr0: u64,
    /// hv's discovery leaves, 4000_0000H to 4000_0006H (hv-abi's `discovery`).
    pub discovery: [Regs; 7],
    /// Whether the backend enters a vCPU in the HLT activity state (hv-virt's `Caps::halt_state`).
    /// Without it, the root's HLT leaves its vCPU active, past the HLT, and the root's idle loop
    /// halts again: nested VMX under WHPX fails entries in that state.
    pub halt_state: bool,
}

/// What the CPU answered while hv handled an exit: CPUID's results, whether it took a WRMSR or a
/// RDMSR, what the RDMSR read, what an IN read, and what the firmware's SMI handler left in the
/// registers. An exit uses at most one of them.
pub struct Observed {
    pub native: Regs,
    pub taken: bool,
    pub input: u32,
    pub read: u64,
    pub smi: Option<SmiRegs>,
}

/// What the CPU answered to an exit for which hv asked it nothing.
pub open spec fn unasked() -> Observed {
    Observed {
        native: Regs { eax: 0, ebx: 0, ecx: 0, edx: 0 },
        taken: false,
        input: 0,
        read: 0,
        smi: None,
    }
}

/// What comes after `handle`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// hv enters the root VP again, raising `raise` in it first if there is one: an exception at
    /// the instruction, which the caller plans as the interrupted event (`hv_virt::event::plan`).
    Enter { raise: Option<Injection> },
    /// The root's MOV to CR0 switched paging on or off, which hv applied: hv flushes the VP's
    /// guest-linear translations, as the processor does, and enters it again.
    Flush,
    /// The root's VMCALL, for the hypercall dispatcher.
    Hypercall,
    /// The root's write of this value to the x2APIC ICR, for `icr::write`. The caller then
    /// completes the WRMSR (`complete`) or raises #GP.
    Icr(u64),
    /// The root's read (`value` is `None`) or write of MTRR `msr`, for the root's MTRR shadow,
    /// which the caller also brings the root's EPT in line with. The caller then completes it or
    /// raises #GP.
    Mtrr { msr: u32, value: Option<u64> },
    /// hv resets the platform: the root's triple fault, an EPT violation or misconfiguration at
    /// the root, an exit that the root's controls rule out, or a re-entry that hv couldn't check.
    Reset,
    /// An exit that isn't one of the root's instructions, for the caller: NMIs, INIT, interrupt
    /// and NMI windows, external interrupts, and the timer.
    Other,
}

/// Completes the root's instruction of `len` bytes: RIP moves past it, which wraps at 32 bits
/// outside 64-bit mode; the blocking by STI or MOV SS that it was under is over; the single-step
/// trap that the processor raises after it is pending (`spec::single_steps`), as VM entry needs it
/// under the HLT that hv completes; and RFLAGS.RF is clear, so the next instruction's breakpoint
/// isn't suppressed. hv completes children's instructions this way too.
pub fn complete<B: ControlBlock>(block: &mut B, len: u8)
    ensures
        final(block).guest() == spec::completed(old(block).guest(), len),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
{
    let efer = block.reg(Reg::Efer);
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    let long = efer & 0x400 != 0 && cs & 0x2000 != 0;
    let rflags = block.reg(Reg::Rflags);
    let steps = rflags & 0x100 != 0 && block.reg(Reg::DebugCtl) & 0x2 == 0;
    let pending = stepped(block.reg(Reg::PendingDebug), steps);
    let rip = block.reg(Reg::Rip);
    let next = (rip as u128 + len as u128) as u64;
    let next = if long {
        next
    } else {
        next & 0xffff_ffff
    };
    block.set_reg(Reg::Rip, next);
    block.set_reg(Reg::PendingDebug, pending);
    block.set_reg(Reg::Rflags, rflags & !RFLAGS_RF);
    let nmi_blocked = block.interruptibility().nmi_blocked;
    block.set_blocking(false, nmi_blocked);
}

fn stepped(pending: u64, steps: bool) -> (v: u64)
    ensures
        v == spec::stepped(pending, steps),
        v < 0x20,
{
    let step: u64 = if steps {
        0x10
    } else {
        0
    };
    assert((pending & 0xf) | step < 0x20) by (bit_vector)
        requires
            step == 0x10 || step == 0,
    ;
    (pending & 0xf) | step
}

/// #GP for the root VP of `block`: with error code 0, except in real mode, where exceptions push no
/// error code and VM entry refuses to deliver one (`spec::gp_injection`).
pub fn gp_injection<B: ControlBlock>(block: &B) -> (i: Injection)
    ensures
        i == spec::gp_injection(block.guest()),
{
    let error_code = if block.reg(Reg::Cr0) & 1 == 0 {
        None
    } else {
        Some(0)
    };
    Injection::Exception { vector: 13, error_code }
}

/// Raises #GP (`gp_injection`) in the root VP of `block` as the processor delivers a fault: with
/// RFLAGS.RF in the image that it pushes (`spec::faulted`), so that the instruction's retry after
/// IRET skips an instruction breakpoint on it. VM entry pushes the guest's RFLAGS as it is.
pub fn raise_gp<B: ControlBlock>(block: &mut B) -> (i: Injection)
    ensures
        final(block).guest() == spec::faulted(old(block).guest()),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        i == spec::gp_injection(old(block).guest()),
{
    let i = gp_injection(block);
    set_rf(block);
    i
}

/// Raises #UD in the root VP of `block` as a fault, as `raise_gp` does.
pub fn raise_ud<B: ControlBlock>(block: &mut B) -> (i: Injection)
    ensures
        final(block).guest() == spec::faulted(old(block).guest()),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        i == spec::ud_injection(),
{
    set_rf(block);
    Injection::Exception { vector: 6, error_code: None }
}

fn set_rf<B: ControlBlock>(block: &mut B)
    ensures
        final(block).guest() == spec::faulted(old(block).guest()),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let rflags = block.reg(Reg::Rflags);
    block.set_reg(Reg::Rflags, rflags | RFLAGS_RF);
}

fn gp<B: ControlBlock>(block: &mut B) -> (n: Next)
    ensures
        final(block).guest() == spec::faulted(old(block).guest()),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        n == spec::gp(old(block).guest()),
{
    Next::Enter { raise: Some(raise_gp(block)) }
}

fn ud<B: ControlBlock>(block: &mut B) -> (n: Next)
    ensures
        final(block).guest() == spec::faulted(old(block).guest()),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        n == spec::ud(),
{
    Next::Enter { raise: Some(raise_ud(block)) }
}

pub(crate) fn edx_eax<B: ControlBlock>(block: &B) -> (v: u64)
    ensures
        v == spec::edx_eax(block.guest()),
{
    ((block.reg(Reg::Gpr(2)) & 0xffff_ffff) << 32) | (block.reg(Reg::Gpr(0)) & 0xffff_ffff)
}

fn out_value(rax: u64, size: u32) -> (v: u32)
    ensures
        v == spec::out_value(rax, size),
{
    if size == 1 {
        (rax & 0xff) as u32
    } else if size == 2 {
        (rax & 0xffff) as u32
    } else {
        (rax & 0xffff_ffff) as u32
    }
}

fn rax_after_in(rax: u64, size: u32, v: u32) -> (r: u64)
    ensures
        r == spec::rax_after_in(rax, size, v),
{
    if size == 1 {
        (rax & !0xffu64) | (v as u64 & 0xff)
    } else if size == 2 {
        (rax & !0xffffu64) | (v as u64 & 0xffff)
    } else {
        v as u64
    }
}

/// Handles exit `info` of the root VP whose control block is `block`, by the root's policies
/// `policy`, with `platform` for what the CPU does on the root's behalf. The ghost result is what
/// the CPU answered.
pub fn handle<B: ControlBlock, P: Platform>(
    block: &mut B,
    info: ExitInfo,
    policy: &Policy,
    platform: &mut P,
) -> (r: (Next, Ghost<Observed>))
    requires
        *policy == old(platform).policy(),
        policy.xcr0 & !old(platform).xcr0_supported() == 0,
    ensures
        (final(block).guest(), r.0) == spec::step(old(block).guest(), info, *policy, r.1@),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let len = info.insn_len;
    let none = Ghost(unasked());

    match info.exit {
        Exit::Cpuid => {
            let leaf = block.reg(Reg::Gpr(0)) as u32;
            let subleaf = block.reg(Reg::Gpr(1)) as u32;
            let (r, observed) = if leaf >= 0x4000_0000 && leaf - 0x4000_0000 < 7 {
                (policy.discovery[(leaf - 0x4000_0000) as usize], none)
            } else {
                let native = platform.cpuid(leaf, subleaf);
                let r = cpuid::view(leaf, subleaf, native, block.reg(Reg::Cr4), policy.cpuid);
                (r, Ghost(Observed { native, ..unasked() }))
            };
            block.set_reg(Reg::Gpr(0), r.eax as u64);
            block.set_reg(Reg::Gpr(3), r.ebx as u64);
            block.set_reg(Reg::Gpr(1), r.ecx as u64);
            block.set_reg(Reg::Gpr(2), r.edx as u64);
            complete(block, len);
            (Next::Enter { raise: None }, observed)
        },
        Exit::Msr { msr: m, write } => handle_msr(block, len, m, write, policy, platform),
        Exit::PortIo { port, size, write, string, .. } => handle_io(
            block,
            len,
            (port, size, write, string),
            policy,
            platform,
        ),
        Exit::Xsetbv => {
            let ecx = block.reg(Reg::Gpr(1)) as u32;
            let value = edx_eax(block);
            match exits::xsetbv(ecx, value, policy.xcr0) {
                Effect::SetXcr0(v) => {
                    proof {
                        exits::proofs::lemma_xsetbv_monotone(
                            ecx,
                            value,
                            policy.xcr0,
                            platform.xcr0_supported(),
                        );
                    }
                    platform.xsetbv(v);
                    complete(block, len);
                    (Next::Enter { raise: None }, none)
                },
                _ => (gp(block), none),
            }
        },
        Exit::CrAccess { cr, op } => match op {
            CrOp::Write { gpr } => if cr == 0 && gpr < 16 {
                (mov_to_cr0(block, len, gpr), none)
            } else if cr == 4 {
                (gp(block), none)
            } else {
                (Next::Reset, none)
            },
            CrOp::Lmsw { source } => if cr == 0 {
                (lmsw(block, len, source), none)
            } else {
                (Next::Reset, none)
            },
            _ => (Next::Reset, none),
        },
        Exit::Invd => decided(block, len, exits::Exit::Invd, policy.halt_state, platform),
        Exit::Getsec => decided(block, len, exits::Exit::Getsec, policy.halt_state, platform),
        Exit::VirtInstruction => decided(block, len, exits::Exit::Vmx, policy.halt_state, platform),
        Exit::Hlt => decided(block, len, exits::Exit::Hlt, policy.halt_state, platform),
        Exit::Monitor => decided(block, len, exits::Exit::Monitor, policy.halt_state, platform),
        Exit::Mwait => decided(block, len, exits::Exit::Mwait, policy.halt_state, platform),
        Exit::TripleFault => decided(
            block,
            len,
            exits::Exit::TripleFault,
            policy.halt_state,
            platform,
        ),
        Exit::Wbinvd => {
            platform.wbinvd();
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        Exit::Pause => {
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        Exit::Hypercall => (Next::Hypercall, none),
        Exit::NestedFault { .. }
        | Exit::NestedMisconfig { .. }
        | Exit::Unsupported { .. }
        | Exit::Exception { .. } => (Next::Reset, none),
        _ => (Next::Other, none),
    }
}

/// The root's MOV to CR0 from general register `gpr`, which exits when it toggles PE or PG
/// (`hv_partition::root::cr`). Outside 64-bit mode the instruction writes the register's low 32
/// bits. hv applies the write as the processor would, and asks for a flush if PG changed.
fn mov_to_cr0<B: ControlBlock>(block: &mut B, len: u8, gpr: u8) -> (n: Next)
    requires
        gpr < 16,
    ensures
        (final(block).guest(), n) == spec::mov_to_cr0(old(block).guest(), len, gpr),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let efer = block.reg(Reg::Efer);
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    let tr = block.reg(Reg::Attributes(Segment::Tr)) & 0xf;
    let source = block.reg(Reg::Gpr(gpr));
    let value = if efer & 0x400 != 0 && cs & 0x2000 != 0 {
        source
    } else {
        source & 0xffff_ffff
    };
    let old = block.reg(Reg::Cr0);
    let s = CrState {
        cr0: old,
        cr3: block.reg(Reg::Cr3),
        cr4: block.reg(Reg::Cr4),
        efer,
        cs_l: cs & 0x2000 != 0,
        tr_16bit: tr == 1 || tr == 3,
    };
    match cr::cr0_write(s, value) {
        Cr0Write::Gp => gp(block),
        Cr0Write::Unsupported => Next::Reset,
        Cr0Write::Write { cr0, efer } => {
            complete(block, len);
            block.set_reg(Reg::Cr0, cr::cr0_runs(cr0));
            block.set_reg(Reg::Efer, efer);
            // The root reads its own PE, NW, and PG from the shadow, and runs with NW clear.
            let (owned, cr4) = block.cr_ownership();
            block.set_cr_ownership(Owned { shadow: cr::cr0_shadow(cr0, cr0), ..owned }, cr4);
            if (cr0 ^ old) & CR0_PG != 0 {
                Next::Flush
            } else {
                Next::Enter { raise: None }
            }
        },
    }
}

/// The root's LMSW of `source`, which exits when it sets PE (`hv_partition::root::cr`).
fn lmsw<B: ControlBlock>(block: &mut B, len: u8, source: u16) -> (n: Next)
    ensures
        (final(block).guest(), n) == spec::lmsw(old(block).guest(), len, source),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let cr0 = cr::cr0_lmsw(block.reg(Reg::Cr0), source);
    complete(block, len);
    block.set_reg(Reg::Cr0, cr0);
    Next::Enter { raise: None }
}

/// Applies what `hv_partition::root::exits::decide` says about exit `e`, where the backend enters
/// a vCPU in the HLT activity state if `halt_state`: the root's HLT halts its vCPU there, and
/// otherwise leaves it active, past the HLT, so that every state that this returns with
/// `Next::Enter` is one that the backend enters.
fn decided<B: ControlBlock, P: Platform>(
    block: &mut B,
    len: u8,
    e: exits::Exit,
    halt_state: bool,
    platform: &mut P,
) -> (r: (Next, Ghost<Observed>))
    ensures
        (final(block).guest(), r.0) == spec::decided(old(block).guest(), len, e, halt_state),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let none = Ghost(unasked());

    match exits::decide(e) {
        Effect::Ud => (ud(block), none),
        Effect::Wbinvd => {
            platform.wbinvd();
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        Effect::Halt => {
            complete(block, len);
            block.set_activity(
                if halt_state {
                    Activity::Halted
                } else {
                    Activity::Active
                },
            );
            (Next::Enter { raise: None }, none)
        },
        Effect::Reset => (Next::Reset, none),
        _ => (gp(block), none),
    }
}

fn handle_msr<B: ControlBlock, P: Platform>(
    block: &mut B,
    len: u8,
    m: u32,
    write: bool,
    policy: &Policy,
    platform: &mut P,
) -> (r: (Next, Ghost<Observed>))
    requires
        *policy == old(platform).policy(),
    ensures
        (final(block).guest(), r.0) == spec::msr_step(
            old(block).guest(),
            len,
            m,
            write,
            *policy,
            r.1@,
        ),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let none = Ghost(unasked());

    if !msr::exits(m, write, &policy.msr_config) {
        return (Next::Other, none);
    }
    let value = if write {
        Some(edx_eax(block))
    } else {
        None
    };
    match msr::handle(m, value, &policy.msr, &policy.msr_config) {
        msr::Outcome::Value(v) => {
            block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
            block.set_reg(Reg::Gpr(2), v >> 32);
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        msr::Outcome::Done => {
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        msr::Outcome::DebugCtl(v) => {
            // The WRMSR retires first, so the single step after it goes by BTF as it was.
            complete(block, len);
            block.set_reg(Reg::DebugCtl, v);
            (Next::Enter { raise: None }, none)
        },
        msr::Outcome::WriteMsr(v) => {
            let taken = platform.write_msr(m, v);
            let observed = Ghost(Observed { taken, ..unasked() });
            if taken {
                complete(block, len);
                (Next::Enter { raise: None }, observed)
            } else {
                (gp(block), observed)
            }
        },
        msr::Outcome::Mtrr => (Next::Mtrr { msr: m, value }, none),
        msr::Outcome::Icr => (Next::Icr(edx_eax(block)), none),
        msr::Outcome::ReadMsr => match platform.read_msr(m) {
            Some(v) => {
                block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
                block.set_reg(Reg::Gpr(2), v >> 32);
                complete(block, len);
                (Next::Enter { raise: None }, Ghost(Observed { taken: true, read: v, ..unasked() }))
            },
            None => (gp(block), none),
        },
        msr::Outcome::Gp => (gp(block), none),
    }
}

/// The root's registers for an access to the SMI command port.
fn smi_regs<B: ControlBlock>(block: &B) -> (r: SmiRegs)
    ensures
        forall|k: int| 0 <= k < 16 ==> #[trigger] r.gpr@[k] == block.guest().reg(Reg::Gpr(k as u8)),
        r.carry == (block.guest().reg(Reg::Rflags) & 1 != 0),
{
    let mut gpr = [0u64;16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|k: int|
                0 <= k < i ==> #[trigger] gpr@[k] == block.guest().reg(Reg::Gpr(k as u8)),
        decreases 16 - i,
    {
        gpr[i] = block.reg(Reg::Gpr(i as u8));
        i += 1;
    }
    SmiRegs { gpr, carry: block.reg(Reg::Rflags) & 1 != 0 }
}

/// Gives the root what the firmware's SMI handler left in its registers.
fn answer_smi<B: ControlBlock>(block: &mut B, answer: SmiRegs)
    ensures
        final(block).guest() == spec::smi_answered(old(block).guest(), answer),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let ghost before = block.guest();
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            block.guest() == spec::with_gprs(before, answer.gpr@, i as nat),
            block.placement() == old(block).placement(),
            old(block).canonical() ==> block.canonical(),
        decreases 16 - i,
    {
        if i != 4 {
            block.set_reg(Reg::Gpr(i as u8), answer.gpr[i]);
        }
        i += 1;
    }
    let rflags = block.reg(Reg::Rflags);
    let carry = if answer.carry {
        1u64
    } else {
        0
    };
    block.set_reg(Reg::Rflags, rflags & !1u64 | carry);
}

/// Handles the root's port I/O exit, whose `access` gives its port, its size, and whether it
/// writes and is string I/O.
fn handle_io<B: ControlBlock, P: Platform>(
    block: &mut B,
    len: u8,
    access: (u16, u8, bool, bool),
    policy: &Policy,
    platform: &mut P,
) -> (r: (Next, Ghost<Observed>))
    requires
        *policy == old(platform).policy(),
    ensures
        (final(block).guest(), r.0) == spec::io_step(
            old(block).guest(),
            len,
            access.0,
            access.1,
            access.2,
            access.3,
            *policy,
            r.1@,
        ),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
{
    let none = Ghost(unasked());

    let (port, size, write, string) = access;
    let size = size as u32;
    if !(size == 1 || size == 2 || size == 4) {
        return (Next::Other, none);
    }
    let rax = block.reg(Reg::Gpr(0));
    let value = if write {
        Some(out_value(rax, size))
    } else {
        None
    };
    let out = io::handle(port, size, value, string, &policy.io);
    if matches!(out, io::Outcome::Gp) {
        return (gp(block), none);
    }
    if string {
        return (Next::Other, none);
    }
    match out {
        io::Outcome::Value(v) => {
            block.set_reg(Reg::Gpr(0), rax_after_in(rax, size, v));
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        io::Outcome::Dropped => {
            complete(block, len);
            (Next::Enter { raise: None }, none)
        },
        io::Outcome::Forward => if write {
            platform.port_out(port, size, out_value(rax, size));
            complete(block, len);
            (Next::Enter { raise: None }, none)
        } else {
            let input = platform.port_in(port, size);
            block.set_reg(Reg::Gpr(0), rax_after_in(rax, size, input));
            complete(block, len);
            (Next::Enter { raise: None }, Ghost(Observed { input, ..unasked() }))
        },
        io::Outcome::Smi => {
            let answer = platform.smi(port, size, write, smi_regs(block));
            answer_smi(block, answer);
            complete(block, len);
            (Next::Enter { raise: None }, Ghost(Observed { smi: Some(answer), ..unasked() }))
        },
        io::Outcome::Config => {
            let input = platform.config_port(port, size, value);
            if write {
                complete(block, len);
                (Next::Enter { raise: None }, none)
            } else {
                block.set_reg(Reg::Gpr(0), rax_after_in(rax, size, input));
                complete(block, len);
                (Next::Enter { raise: None }, Ghost(Observed { input, ..unasked() }))
            }
        },
        io::Outcome::Gp => (gp(block), none),
    }
}

} // verus!
