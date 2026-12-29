// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's run does with the control-register accesses that it handles itself, and what
//! hv's own handlers of its other exits may do to the VP (`own::handle`).

use vstd::prelude::*;

use hv_abi_verus::policy::hypercall_msr::ENABLE;
use hv_abi_verus::policy::{
    HANDLEABLE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT,
    MSR_TSC_FREQUENCY, MSR_VP_INDEX,
};
use hv_abi_verus::vp::WakeSet;
use hv_hwspec::bits::bit;
use hv_hwspec::cr::{cr0_after_mov, efer_after_mov_to_cr0, mov_to_cr0_faults, mov_to_cr4_faults};
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Mov, encodes};
use hv_hwspec::linear::Features;
use hv_shootdown::partition::Kick;
use hv_spec::abi::child;
use hv_spec::exit::handled::cr::child_cr4_features;
use hv_spec::exit::{ApicAccess, mov_size};
use hv_spec::prim::CpuId;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{CHILD_CR0, Fixed, Owned, Reg, Segment};
use hv_vlapic::registers::Effect;

use super::call::CallRegs;
use super::call::flush::Call;
use super::call::spec::{model, models, result_value, returns, with_result};
use super::calls::Call as Logged;
use super::fetch::spec::fetched_at;
use super::own;
use super::{ApicBus, Handled, HostRead};
use crate::apic::access::spec::{page_gpa, spec_page_index};
use crate::apic::access::{Access, Outcome};
use crate::directory::Records;
use crate::directory::ipi::Trace;
use crate::directory::ipi::spec::reported;
use crate::directory::slot::Claim;
use crate::directory::spec::key;
use crate::exits::{IA32_PRED_CMD, OWNED_CR0, OWNED_CR4, cr4_run};
use crate::record::Record;
use crate::root::hvctl::spec::operand;
use crate::root::spec::{completed, cr_state, long_mode, with_edx_eax};
use crate::switch::IA32_XSS;
use crate::vps::xsave::spec::xcr0_ok;

verus! {

impl<'a, R, M: Records<R>, K: Kick> ApicBus<'a, R, M, K> {
    pub open spec fn wf(&self) -> bool {
        self.directory().wf() && self.partition() < self.directory().len() && self.cpu()
            < self.directory().cpus()
    }

    /// The key of the slot of the bus's VP (`ApicBus::slot`).
    pub open spec fn key(&self) -> nat {
        key(self.partition() as nat, self.vp() as nat)
    }

    /// `claim` is the bus's VP's, in its slot (`ApicBus::slot`).
    pub open spec fn holds(&self, claim: Claim<R, M>) -> bool {
        &&& claim.wf()
        &&& claim.instance_id() == self.directory().run_id(
            self.partition() as nat,
            self.vp() as nat,
        )
        &&& claim.key() == self.key()
    }

    /// Only a completed ICR sends, of the x2APIC interface if `x2apic` and of the xAPIC page
    /// otherwise. Its bitmap describes the receipts in this sender's directory, not a second read
    /// of the targets' activity after the delivery.
    #[verifier::opaque]
    pub open spec fn routed(
        &self,
        o: Outcome,
        x2apic: bool,
        wake: Option<WakeSet>,
        trace: Option<Trace>,
    ) -> bool {
        match o {
            Outcome::Written(Effect::Ipi(icr)) => trace matches Some(t) && self.directory().sent(
                self.partition(),
                self.vp(),
                icr,
                x2apic,
                reported(wake),
                t,
            ),
            _ => wake is None && trace is None,
        }
    }
}

/// The value that a MOV to a control register from general register `gpr` writes in guest `g`:
/// the register's low 32 bits outside 64-bit mode.
pub open spec fn source(g: Guest, gpr: u8) -> u64 {
    if long_mode(g) {
        g.reg(Reg::Gpr(gpr))
    } else {
        g.reg(Reg::Gpr(gpr)) & 0xffff_ffff
    }
}

/// `msr` is a synthetic MSR that places a page: the hypercall page's, or the reference TSC page's.
pub open spec fn places_page(msr: u32) -> bool {
    msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC
}

/// The calls that a run made of its host, which were `made`, with the read of the VP directory's
/// mirror (`Host::page_read`) that exit `e` asks for if it's an RDMSR of a synthetic MSR that places
/// a page, with the value that hv read, `read`'s.
pub open spec fn paged(made: Seq<Logged>, e: Exit, read: HostRead) -> Seq<Logged> {
    if e matches Exit::Msr { msr, write: false } && places_page(msr) {
        made.push(Logged::Page(e->Msr_msr, read.value))
    } else {
        made
    }
}

/// The calls that a run made of its host, which were `made`, once hv served exit `e` of a VP with
/// guest state `g` itself, from what it read of the host, `read`: the read of a page's MSR that an
/// RDMSR answers (`paged`), and the ones that `own::handle` asks for (`own::spec::calls`).
pub open spec fn served_calls(made: Seq<Logged>, g: Guest, e: Exit, read: HostRead) -> Seq<Logged> {
    paged(own::spec::calls(made, g, e), e, read)
}

/// The TLFS refuses guest `g`'s VMCALL with #UD (hv-spec's `exit::refused`), for a partition whose
/// hypercall page hv keeps, with hypercall MSR `msr`: outside protected mode (CR0.PE clear), above
/// CPL 0 (SS.DPL, as hv-spec's `cpl` reads it), or while the page is disabled.
pub open spec fn vmcall_refused(g: Guest, msr: u64) -> bool {
    ||| g.reg(Reg::Cr0) & 1 == 0
    ||| (g.reg(Reg::Attributes(Segment::Ss)) >> 5u64) & 3 != 0
    ||| msr & ENABLE == 0
}

/// The #GP that hv raises at an instruction.
pub open spec fn gp() -> Handled {
    Handled::Raise { vector: 13, error_code: Some(0) }
}

/// If paging went on or off from guest `before` to `after` (CR0.PG), or CR4 changed, whose bits
/// say how the CPU translates, a CPU that may cache guest-linear translations under the VP tags
/// `linear` holds none of guest `after`'s: hv drops them, as it completes the MOV to CR0 or CR4
/// itself, at least where the MOV would have. It's opaque, so that `child::handle_exit`'s query
/// only passes it on.
#[verifier::opaque]
pub open spec fn paging_flushed(before: Guest, after: Guest, linear: Set<u64>) -> bool {
    before.reg(Reg::Cr0) & 0x8000_0000 != after.reg(Reg::Cr0) & 0x8000_0000 || before.reg(Reg::Cr4)
        != after.reg(Reg::Cr4) ==> !linear.contains(after.vp_tag)
}

/// A child's MOV of `value` to CR0, of `len` bytes, in guest `g` on a backend that keeps the bits
/// `fixed` set, which exited because it changes a bit that hv owns (`exits::mov_to_cr0`): #GP where
/// the processor faults; else the instruction completed, with the child running with the bits that
/// hv owns as hv sets them and reading them from the shadow, with IA32_EFER.LMA following the new
/// PG, and with the VP's guest-linear translations dropped if paging went on or off
/// (`Handled::Paging`).
pub open spec fn write_cr0(g: Guest, value: u64, len: u8, fixed: Fixed) -> (Guest, Handled) {
    let s = cr_state(g);
    if mov_to_cr0_faults(s, value) {
        (g, gp())
    } else {
        let after = cr0_after_mov(value);
        let owned = Guest {
            cr0_owned: Owned { mask: OWNED_CR0, shadow: after & OWNED_CR0 },
            ..completed(g, len)
        };
        (
            owned.with_reg(Reg::Cr0, (after & !CHILD_CR0) | fixed.cr0).with_reg(
                Reg::Efer,
                efer_after_mov_to_cr0(s, value),
            ),
            if bit(value, 31) != bit(s.cr0, 31) {
                Handled::Paging
            } else {
                Handled::Done
            },
        )
    }
}

/// A child's MOV of `value` to CR4, of `len` bytes, in guest `g` on a backend that keeps the bits
/// `fixed` set, which exited because it changes a bit that hv owns (`exits::mov_to_cr4`): #GP where
/// a processor faults without the features that hv hides (hv-spec's `child_cr4_features`); else the
/// instruction completed, with the child running with the bits that hv owns as hv sets them
/// (`exits::cr4_run`) and reading them from the shadow, and with the VP's guest-linear translations
/// dropped (`Handled::Paging`), whichever bits the MOV changes, since a processor drops them for
/// some.
pub open spec fn write_cr4(g: Guest, value: u64, len: u8, fixed: Fixed) -> (Guest, Handled) {
    if mov_to_cr4_faults(child_cr4_features(), cr_state(g), value) {
        (g, gp())
    } else {
        let owned = Guest {
            cr4_owned: Owned { mask: OWNED_CR4, shadow: value & OWNED_CR4 },
            ..completed(g, len)
        };
        (owned.with_reg(Reg::Cr4, cr4_run(value, fixed.cr4)), Handled::Paging)
    }
}

/// A child's MOV to or from control register `cr` (`op`), of `len` bytes, in guest `g` with task
/// priority `cr8`, on a backend that keeps the bits `fixed` set, as the run handles it
/// (`child::cr_access`): the guest and the task priority
/// after it, and what hv did. A read of CR8 gives the task priority, and a write sets it, or raises
/// #GP for a value beyond bits 3:0 (`exits::mov_to_cr8`); a write of CR0 goes as `write_cr0`
/// says, and one of CR4 as `write_cr4` does; the others go to the VMM.
pub open spec fn cr_access(g: Guest, cr8: u8, cr: u8, op: CrOp, len: u8, fixed: Fixed) -> (
    Guest,
    u8,
    Handled,
) {
    match op {
        CrOp::Read { gpr } => if cr == 8 {
            (completed(g.with_reg(Reg::Gpr(gpr), cr8 as u64), len), cr8, Handled::Done)
        } else {
            (g, cr8, Handled::Vmm)
        },
        CrOp::Write { gpr } => {
            let value = source(g, gpr);
            if cr == 8 {
                if value >> 4 == 0 {
                    (completed(g, len), value as u8, Handled::Done)
                } else {
                    (g, cr8, gp())
                }
            } else if cr == 0 {
                (write_cr0(g, value, len, fixed).0, cr8, write_cr0(g, value, len, fixed).1)
            } else if cr == 4 {
                (write_cr4(g, value, len, fixed).0, cr8, write_cr4(g, value, len, fixed).1)
            } else {
                (g, cr8, Handled::Vmm)
            }
        },
        _ => (g, cr8, Handled::Vmm),
    }
}

/// The code that a child's VP with guest `g` runs, as hv-spec's `exit::code_mode` reads it from the
/// VP's registers: 64-bit code with IA32_EFER.LMA and CS.L (`root::spec::long_mode`), and
/// otherwise code whose default operand size CS.D, bit 14 of CS's access rights, chooses.
pub open spec fn code_mode(g: Guest) -> Mode {
    if long_mode(g) {
        Mode::Long
    } else {
        Mode::Legacy { d: g.reg(Reg::Attributes(Segment::Cs)) & 0x4000 != 0 }
    }
}

/// hv-spec's access `op` is the MOV that a stage B VP with guest `g` made to its xAPIC page as
/// `access`, `len` bytes long, with general register `gpr` and the value `value` that it writes
/// (`Exit::Apic`'s conditions): a 4-byte MOV that its bytes encode in the VP's code (`code_mode`),
/// a load for a read and a store for a write, at a multiple of 16 in the page, of the register
/// there; a load's register is `gpr`, and `value` is the store's register or immediate, as the
/// root's hv-ctl reads them (`root::hvctl::spec::operand`), and 0 for a load. Its bytes are the
/// ones that hv fetched at the VP's CS:RIP on the CPU and after the runs of guests that `at` gives
/// (`fetch::spec::fetched_at`), with the paging features of hv's CPUs, which `Host::features` has.
pub open spec fn page_op(
    g: Guest,
    access: Access,
    op: ApicAccess,
    gpr: u8,
    len: u8,
    value: u64,
    at: (CpuId, nat),
) -> bool {
    let gpa = page_gpa(access);
    &&& access is PageRead || access is PageWrite
    &&& op matches ApicAccess::Page { index, mov, len: l, insn } && {
        &&& gpa % 16 == 0
        &&& index == spec_page_index(gpa) as nat
        &&& l == len as nat
        &&& mov_size(mov) == 4
        &&& (mov is Load) == (access is PageRead)
        &&& encodes(code_mode(g), insn, mov, l)
        &&& exists|f: Features| #[trigger] fetched_at(f, at.0, at.1, g, insn)
        &&& mov matches Mov::Load { dst, .. } ==> dst.index == gpr
        &&& value == operand(g, mov)
    }
}

/// Guest `g` once hv serves a stage B VP's access `access` to its vLAPIC, of `len` bytes, with
/// outcome `o` (`child::vlapic_access`): a read completes with its value in EDX:EAX, or, for a MOV
/// from CR8 or a load from the xAPIC page, in general register `gpr`; a write completes; and a
/// fault, a slot that holds no APIC side, and an access to the xAPIC page that the vLAPIC doesn't
/// claim, leave `g` as it was. It's opaque, so that `handle_exit`, which needs only that the VP's
/// controls stay, doesn't unfold it.
#[verifier::opaque]
pub open spec fn vlapic_access(g: Guest, access: Access, o: Outcome, gpr: u8, len: u8) -> Guest {
    match o {
        Outcome::Read(value) => if access is Cr8Read || access is PageRead {
            completed(g.with_reg(Reg::Gpr(gpr), value), len)
        } else {
            completed(with_edx_eax(g, value), len)
        },
        Outcome::Written(_) => completed(g, len),
        _ => g,
    }
}

/// Guest `g` once CPUID wrote its results `r` (`exits::cpuid::child_cpuid`, below 2^32 each) to
/// EAX, EBX, ECX, and EDX, whose high halves it clears.
pub open spec fn with_cpuid(g: Guest, r: (nat, nat, nat, nat)) -> Guest {
    g.with_reg(Reg::Gpr(0), r.0 as u64).with_reg(Reg::Gpr(3), r.1 as u64).with_reg(
        Reg::Gpr(1),
        r.2 as u64,
    ).with_reg(Reg::Gpr(2), r.3 as u64)
}

/// What `own::handle` may do to the child's VP of record `before`, which it leaves as `after`:
/// set general registers, and the VP's XCR0, only to one that XSETBV loads for its XSAVE
/// components (`vps::xsave::spec::xcr0_ok`, as `exits::xsetbv` returns it), and IA32_XSS (the last
/// of `switch::SWITCHED_MSRS`) in its record, then, if it completed the instruction of `len` bytes
/// (`done`), complete it (`root::spec::completed`). The rest of the block stays as it was: its
/// controls, the bits of CR0 and CR4 that hv owns, IA32_DEBUGCTL, the activity, and the planned
/// injection among them.
#[verifier::opaque]
pub open spec fn handled<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    done: bool,
    len: u8,
) -> bool {
    let g = if done {
        completed(before.block.guest(), len)
    } else {
        before.block.guest()
    };
    &&& after.block.guest() == (Guest { regs: after.block.guest().regs, ..g })
    &&& forall|r: Reg| !(r is Gpr) ==> #[trigger] after.block.guest().reg(r) == g.reg(r)
    &&& after.block.placement() == before.block.placement()
    &&& before.block.canonical() ==> after.block.canonical()
    &&& forall|c: Caps| #[trigger] after.block.filter_ok(c) == before.block.filter_ok(c)
    &&& after == (Record { block: after.block, xcr0: after.xcr0, msrs: after.msrs, ..before })
    &&& after.msrs@.subrange(0, 6) == before.msrs@.subrange(0, 6)
    &&& after.xcr0 == before.xcr0 || xcr0_ok(after.xcr0, before.limits.features)
}

/// MSR `msr` is one that a partition's MSR policy can hold (hv-abi's `HANDLEABLE_MSRS`), which
/// `Host::covered` asks the policy of.
pub open spec fn handleable(msr: u32) -> bool {
    exists|i: int| 0 <= i < HANDLEABLE_MSRS@.len() && HANDLEABLE_MSRS@[i] == msr
}

/// Block `after` is `before` once hv answered the RDMSR, `len` bytes long, that the VP exited on
/// with `v` in EDX:EAX, which left it as `mid` (`root::spec::with_edx_eax`), and then completed the
/// instruction (`root::spec::completed`). `mid` lets the proofs over the VP's record name the
/// record between the two steps (`switch::synthetic::lemma_msr_read`).
pub open spec fn msr_answered<B: ControlBlock>(
    before: B,
    mid: B,
    after: B,
    v: u64,
    len: u8,
) -> bool {
    &&& mid.guest() == with_edx_eax(before.guest(), v)
    &&& after.guest() == completed(mid.guest(), len)
}

/// Block `after` is `before` once hv wrote `v` to general register `gpr`, which left it as `mid`,
/// and then completed the instruction, `len` bytes long: a MOV from CR8 (`child::cr_access`).
/// `mid` lets the proofs name the record between the two steps (`switch::cr_exit`).
pub open spec fn gpr_answered<B: ControlBlock>(
    before: B,
    mid: B,
    after: B,
    gpr: u8,
    v: u64,
    len: u8,
) -> bool {
    &&& mid.guest() == before.guest().with_reg(Reg::Gpr(gpr), v)
    &&& after.guest() == completed(mid.guest(), len)
}

/// Block `after` is `before` once hv served a stage B VP's vLAPIC access `access`, of `len` bytes,
/// with outcome `o` (`vlapic_access`), as the proofs over the VP's record name it: for a read, through
/// a block between hv's write of the value and its completion of the instruction, to general register
/// `gpr` for a MOV from CR8 or a load from the xAPIC page (`gpr_answered`), and to EDX:EAX otherwise
/// (`msr_answered`).
pub open spec fn access_answered<B: ControlBlock>(
    before: B,
    after: B,
    access: Access,
    o: Outcome,
    gpr: u8,
    len: u8,
) -> bool {
    match o {
        Outcome::Read(v) => if access is Cr8Read || access is PageRead {
            exists|mid: B| #[trigger] gpr_answered(before, mid, after, gpr, v, len)
        } else {
            exists|mid: B| #[trigger] msr_answered(before, mid, after, v, len)
        },
        _ => true,
    }
}

/// Block `mid` is `before` once hv completed the instruction, `len` bytes long: the first step of
/// a MOV to CR0 or CR4 that hv takes (`child::write_cr0`, `write_cr4`), which lets the proofs name
/// the record between its steps (`switch::cr_exit`).
pub open spec fn completed_to<B: ControlBlock>(before: B, mid: B, len: u8) -> bool {
    mid.guest() == completed(before.guest(), len)
}

/// Block `after` is `before` once hv answered the CPUID, `len` bytes long, that the VP exited on
/// with results `r` in EAX, EBX, ECX, and EDX (`with_cpuid`), which left it as `mid`, and then
/// completed the instruction (`root::spec::completed`). `mid` lets the proofs over the VP's record
/// name the record between the two steps (`switch::cpuid::lemma_cpuid_return`).
pub open spec fn cpuid_answered<B: ControlBlock>(
    before: B,
    mid: B,
    after: B,
    r: (nat, nat, nat, nat),
    len: u8,
) -> bool {
    &&& mid.guest() == with_cpuid(before.guest(), r)
    &&& after.guest() == completed(mid.guest(), len)
}

/// Block `after` is `before` once hv returned from the child's call, from its VMCALL of `len`
/// bytes, with status `st` and `reps` reps completed (`call::returned`): the result in RAX, or in
/// EDX:EAX outside 64-bit mode (`call::spec::with_result`), which left it as `mid`, and then the
/// VMCALL completed (`root::spec::completed`). `mid` lets the proofs over the VP's record name the
/// record between the two steps (`switch::fast::lemma_fast_return`).
pub open spec fn call_answered<B: ControlBlock>(
    before: B,
    mid: B,
    after: B,
    st: u16,
    reps: u16,
    len: u8,
) -> bool {
    &&& reps <= 0xfff
    &&& mid.guest() == with_result(before.guest(), result_value(st, reps))
    &&& after.guest() == completed(mid.guest(), len)
}

/// A child's call that registers `r` pass returned from block `before` to `after`, its VMCALL `len`
/// bytes, for the input that hv read, `input` (`fast::flush_call`): call `c`, hv-spec's
/// `child_call` of the call's registers and that input (`call::spec::models`), returned its status
/// and reps through block `mid` (`call_answered`).
pub open spec fn call_returned<B: ControlBlock>(
    r: CallRegs,
    input: Option<Seq<u8>>,
    before: B,
    after: B,
    len: u8,
) -> bool {
    exists|c: Call, mid: B|
        #![trigger models(c, child::call(model(r), input)), call_answered(before, mid, after, returns(c).0, returns(c).1, len)]
        {
            &&& models(c, child::call(model(r), input))
            &&& call_answered(before, mid, after, returns(c).0, returns(c).1, len)
        }
}

/// MSR `msr` is a synthetic MSR that hv answers in the run (`child::synthetic`): one that places a
/// page, or one that the guest only reads.
pub open spec fn synthetic_msr(msr: u32) -> bool {
    ||| msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC
    ||| msr == MSR_VP_INDEX || msr == MSR_TSC_FREQUENCY || msr == MSR_TIME_REF_COUNT
}

/// The exits that hv handles itself, never leaving them to the VMM (`own::handle`): XSETBV,
/// RDPMC, MWAIT, MONITOR, GETSEC, the virtualization instructions, INVD, WBINVD, PAUSE, and the
/// accesses to IA32_XSS and IA32_PRED_CMD. They are every exit that hv handles but the ones that
/// the run handles itself (`child::handle_exit`), CPUID among them (`child::cpuid_exit`).
pub open spec fn host_handles(e: Exit) -> bool {
    match e {
        Exit::Xsetbv
        | Exit::Rdpmc
        | Exit::Mwait
        | Exit::Monitor
        | Exit::Getsec
        | Exit::VirtInstruction
        | Exit::Invd
        | Exit::Wbinvd
        | Exit::Pause => true,
        Exit::Msr { msr, .. } => msr == IA32_XSS || msr == IA32_PRED_CMD,
        _ => false,
    }
}

} // verus!
