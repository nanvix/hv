// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The ABI's encoding (docs/abi.md): how the root's registers carry a hypercall's control word
//! and result, how hv decodes a call from them and its input (`decode`), what CPL the root calls
//! hv at, hv's discovery leaves, and the CPUID bits that follow a VP's registers (`cpuid`). hv-abi
//! defines the encoding, and the definitions here use its values through hv-abi-verus, whose
//! constants are checked against hv-abi at compile time.
//!
//! The model names a register by its TLFS number (`RegisterName`). Values are integers: a
//! 64-bit register's value is below 2^64, and a segment register's is its 128-bit TLFS format. A
//! register that a VP's map doesn't hold has its reset value (`reg_value`, `reset_value`).
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_abi_verus::discovery::{self, privileges};
use hv_abi_verus::hypercall::{call_result, control, status};
use hv_abi_verus::policy::{
    LEAF_1_FEATURES, LEAF_1_OFFERED, LEAF_7_0_FEATURES, LEAF_7_0_OFFERED, LEAF_7_1_OFFERED,
    LEAF_7_2_OFFERED, LEAF_7_N_FEATURES, LEAF_8000_0001_FEATURES, LEAF_8000_0001_OFFERED,
    LEAF_8000_0007_FEATURES, LEAF_8000_0007_OFFERED, LEAF_8000_0008_FEATURES,
    LEAF_8000_0008_OFFERED,
};
use hv_abi_verus::register::{RegisterName, register_name};
use hv_abi_verus::vp::dispatch_outcome;

use crate::exit::Exit;
use crate::hypercall::vp::max_vps;
use crate::hypercall::{Outcome, Status};
use crate::prim::*;
use crate::state::{CpuidKey, Platform, Vp};

pub mod apic;
pub mod child;
pub mod cpuid;
pub mod decode;
pub mod encode;
pub mod explain;
pub mod held;
pub mod latched;
pub mod pages;
pub mod registers;
pub mod xsave;

verus! {

/// The model's name for register `name`.
pub open spec fn reg(name: RegisterName) -> RegId {
    name.0 as nat
}

/// The length of the VMCALL instruction without prefixes, `0F 01 C1`. A VMCALL with prefixes is
/// longer, up to 15 bytes, and hv resumes the root past the whole instruction, as the VM exit
/// reports its length (`past_vmcall`).
pub spec const VMCALL_LENGTH: nat = 3;

/// The values of a 64-bit register: below 2^64.
pub spec const U64_RANGE: nat = 0x1_0000_0000_0000_0000;

/// The value of the field of `word` that starts at bit `shift` and holds values below `range`.
pub open spec fn field(word: nat, shift: nat, range: nat) -> nat {
    (word / pow2(shift)) % range
}

/// A segment register's value, in hv-abi's `SegmentRegister` format: the base in bits 63:0, the
/// limit in bits 95:64, the selector in bits 111:96, and the attributes in bits 127:112.
pub open spec fn segment(base: nat, limit: nat, selector: nat, attributes: nat) -> int {
    (base + limit * 0x1_0000_0000_0000_0000 + selector * 0x1_0000_0000_0000_0000_0000_0000
        + attributes * 0x1_0000_0000_0000_0000_0000_0000_0000) as int
}

/// A table register's value (GDTR, IDTR), in hv-abi's `TableRegister` format: the limit in bits
/// 63:48, and the base in bits 127:64.
pub open spec fn table(base: nat, limit: nat) -> int {
    (limit * 0x1_0000_0000_0000 + base * 0x1_0000_0000_0000_0000) as int
}

/// Register `id`'s value in a VP's reset state, which `CreateVp` gives a new VP: the architectural
/// state after power-up (Intel SDM Vol. 3A, Table 10-1), as KVM and the Microsoft hypervisor
/// create VPs. The VP starts in real mode at the reset vector, with CS's base FFFF_0000h and IP
/// FFF0h. RDX holds the processor signature, CPUID.01H:EAX, which a new VP's empty CPUID table
/// gives as 0, and every register not listed here is 0.
pub open spec fn reset_value(id: RegId) -> int {
    if id == reg(register_name::RIP) {
        0xFFF0
    } else if id == reg(register_name::RFLAGS) {
        2
    } else if id == reg(register_name::CR0) {
        0x6000_0010
    } else if id == reg(register_name::XFEM) {
        1
    } else if id == reg(register_name::DR6) {
        0xFFFF_0FF0
    } else if id == reg(register_name::DR7) {
        0x400
    } else if id == reg(register_name::PAT) {
        0x0007_0406_0007_0406
    } else if id == reg(register_name::CS) {
        segment(0xFFFF_0000, 0xFFFF, 0xF000, 0x9B)
    } else if id == reg(register_name::ES) || id == reg(register_name::SS) || id == reg(
        register_name::DS,
    ) || id == reg(register_name::FS) || id == reg(register_name::GS) {
        segment(0, 0xFFFF, 0, 0x93)
    } else if id == reg(register_name::LDTR) {
        segment(0, 0xFFFF, 0, 0x82)
    } else if id == reg(register_name::TR) {
        segment(0, 0xFFFF, 0, 0x8B)
    } else if id == reg(register_name::GDTR) || id == reg(register_name::IDTR) {
        table(0, 0xFFFF)
    } else if id == xsave::XSAVE_REST {
        (0x1F80 * 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000) as int
    } else {
        0
    }
}

/// Register `id`'s value in `regs`, the registers that the model keeps for a VP: one that `regs`
/// doesn't hold has its reset value, as `state::Vp` says.
pub open spec fn reg_value(regs: Regs, id: RegId) -> int {
    if regs.contains_key(id) {
        regs[id]
    } else {
        reset_value(id)
    }
}

/// The call code of control word `rcx`.
pub open spec fn code(rcx: nat) -> nat {
    field(rcx, 0, control::CODE as nat + 1)
}

/// Control word `rcx` makes a fast call.
pub open spec fn fast(rcx: nat) -> bool {
    (rcx / (control::FAST as nat)) % 2 == 1
}

/// The rep count of control word `rcx`.
pub open spec fn rep_count(rcx: nat) -> nat {
    field(rcx, control::REP_COUNT_SHIFT as nat, control::MAX_REPS as nat + 1)
}

/// The rep start index of control word `rcx`.
pub open spec fn rep_start(rcx: nat) -> nat {
    field(rcx, control::REP_START_SHIFT as nat, control::MAX_REPS as nat + 1)
}

/// The control word with call code `code`, the fast flag if `fast`, rep count `count`, and rep
/// start index `start`, all in range.
pub open spec fn control_word(code: nat, fast: bool, count: nat, start: nat) -> nat {
    code + (if fast {
        control::FAST as nat
    } else {
        0
    }) + count * pow2(control::REP_COUNT_SHIFT as nat) + start * pow2(
        control::REP_START_SHIFT as nat,
    )
}

/// Control word `rcx` sets no reserved bit: it is exactly its fields.
pub open spec fn control_wf(rcx: nat) -> bool {
    rcx == control_word(code(rcx), fast(rcx), rep_count(rcx), rep_start(rcx))
}

/// The ABI status value of `st`.
pub open spec fn status_value(st: Status) -> nat {
    match st {
        Status::Success => status::SUCCESS.0 as nat,
        Status::Invalid { code } => code,
        Status::InsufficientMemory => status::INSUFFICIENT_MEMORY.0 as nat,
    }
}

/// The result value in RAX of a call that completes with `st` and `reps` reps completed.
pub open spec fn result_value(st: Status, reps: nat) -> nat {
    status_value(st) + reps * pow2(call_result::REPS_SHIFT as nat)
}

/// A VP with registers `regs` runs in 64-bit mode: IA32_EFER.LMA (bit 10) and CS.L, bit 13 of
/// CS's attributes, which the TLFS segment format holds at bit 112.
pub open spec fn long_mode(regs: Regs) -> bool {
    &&& field(reg_value(regs, reg(register_name::EFER)) as nat, 10, 2) == 1
    &&& field(reg_value(regs, reg(register_name::CS)) as nat, 125, 2) == 1
}

/// IA32_DEBUGCTL (MSR 1D9H), which the model holds for every VP, outside hv-abi's register names.
/// A child's reads back 0, since hv accepts its LBR and BTF but ignores both (hv-abi's `policy`).
/// The root's is its own: its WRMSR exits set it (`exit::handled_effect`), to LBR, BTF, and the
/// freezes of its branch records and counters (bits 11 and 14) at most, where every CPU takes them,
/// BTF alone on AMD, and raise #GP for any other bit; and a #DB that it takes, which doesn't exit,
/// clears BTF and LBR, so the root's run may leave it at any value (`env::run`).
pub spec const DEBUGCTL: RegId = 0x1_0000_0005;

/// `regs` once the VMCALL that they made, `len` bytes long, completes, as hv completes every
/// instruction that it emulates (hv-vp's `root::completed`), a child's HLT among them
/// (`exit::saved`): RIP past the instruction, wrapping at 2^64 in 64-bit mode and at 2^32 outside
/// it; the interrupt state without the blocking by STI or MOV SS that the instruction was under
/// (TLFS `InterruptShadow`, bit 0); RFLAGS.RF (bit 16) clear, as after every instruction that
/// completes; and the single step that the VMCALL raises pending (`stepped`).
pub open spec fn past_vmcall(regs: Regs, len: nat) -> Regs {
    let rip = reg(register_name::RIP);
    let width = if long_mode(regs) {
        U64_RANGE
    } else {
        0x1_0000_0000
    };
    let state = reg(register_name::INTERRUPT_STATE);
    let shadow = field(reg_value(regs, state) as nat, 0, 2);
    let rflags = reg(register_name::RFLAGS);
    let flags = reg_value(regs, rflags) as nat;
    stepped(regs).insert(rip, (reg_value(regs, rip) + len) % (width as int)).insert(
        state,
        reg_value(regs, state) - shadow,
    ).insert(rflags, flags - field(flags, 16, 2) * pow2(16))
}

/// `regs` once an instruction that the VP executed completes: the pending debug exceptions (hv-abi's
/// `PendingDebugException`) keep the breakpoints met, bits 3:0, and have a single step, bit 4,
/// pending exactly when RFLAGS.TF (bit 8) is set and IA32_DEBUGCTL.BTF (bit 1, `DEBUGCTL`) is
/// clear, as hv-vp's `root::spec::stepped` and `single_steps` have it: under BTF, the processor
/// steps on branches only, and hv completes no branch. A child's BTF is always clear.
pub open spec fn stepped(regs: Regs) -> Regs {
    let pending = reg(register_name::PENDING_DEBUG_EXCEPTION);
    let flags = reg_value(regs, reg(register_name::RFLAGS)) as nat;
    let btf = field(reg_value(regs, DEBUGCTL) as nat, 1, 2);
    let step: nat = if field(flags, 8, 2) == 1 && btf == 0 {
        0x10
    } else {
        0
    };
    regs.insert(pending, (field(reg_value(regs, pending) as nat, 0, 16) + step) as int)
}

/// The root VP's registers once hv returns `outcome` from its VMCALL, `len` bytes long
/// (`hypercall::vmcall_return`). A completed call returns the result value in RAX, past the
/// VMCALL; none of the calls that complete this way has outputs in registers. A continued rep call
/// changes only the start index in RCX, to the first rep left, and the root executes the VMCALL
/// again.
pub open spec fn vmcall_return(regs: Regs, outcome: Outcome, len: nat) -> Regs {
    match outcome.status {
        Some(st) => past_vmcall(regs, len).insert(
            reg(register_name::RAX),
            result_value(st, outcome.reps) as int,
        ),
        None => {
            let rcx = reg_value(regs, reg(register_name::RCX)) as nat;
            let next = control_word(code(rcx), fast(rcx), rep_count(rcx), outcome.reps);
            regs.insert(reg(register_name::RCX), next as int)
        },
    }
}

/// The exits that hv forwards to the VMM, each with its TLFS message in the run page: MMIO
/// (`UNMAPPED_GPA`, `GPA_INTERCEPT`), an MSR outside the policy (`MSR_INTERCEPT`), a triple fault
/// (`UNRECOVERABLE_EXCEPTION`), port I/O (`IO_PORT_INTERCEPT`), a child's VMCALL
/// (`HYPERCALL_INTERCEPT`), HLT (`X64_HALT`), an open window (`X64_INTERRUPTION_DELIVERABLE`), an
/// entry that hv's checks refuse (`INVALID_VP_REGISTER_VALUE`), and a stage B vLAPIC's EOI broadcast
/// (`X64_APIC_EOI`).
pub open spec fn for_vmm(exit: Exit) -> bool {
    ||| exit is Mmio || exit is UnknownMsr || exit is TripleFault || exit is PortIo
        || exit is Vmcall || exit is Hlt || exit is Deliverable || exit is EntryRefused
    ||| exit is Apic && crate::exit::eoi_broadcast(exit->result)
}

/// The root VP's registers once DispatchVp returns, after `exit` ended the child's run
/// (`exit::dispatch_return`): the call succeeds, past the VMCALL, `len` bytes long, with its
/// outcome in RDX. An exit for the VMM gives `EXIT`, and its message is in the run page, root
/// memory, which the model leaves out. Any other return carries nothing for the VMM and gives
/// `INTERRUPTED`, on which hvdrv dispatches again: a physical interrupt or an NMI, or one of hv's
/// bounds on a dispatch (`Exit::Yield`), after which the child resumes where it stopped
/// (docs/abi.md).
pub open spec fn dispatch_return(root: Regs, exit: Exit, len: nat) -> Regs {
    let outcome = if for_vmm(exit) {
        dispatch_outcome::EXIT.0
    } else {
        dispatch_outcome::INTERRUPTED.0
    };
    past_vmcall(root, len).insert(
        reg(register_name::RAX),
        result_value(Status::Success, 0) as int,
    ).insert(reg(register_name::RDX), outcome as int)
}

/// The root VP's registers once DispatchVp returns `halted` (stage B): the call succeeds, past the
/// VMCALL, `len` bytes long, with `HALTED` in RDX. The VP slept without an exit message: a halted
/// VP with nothing to take, or one that waits for a SIPI (docs/abi.md, "Stage B", halts).
pub open spec fn halted_return(root: Regs, len: nat) -> Regs {
    past_vmcall(root, len).insert(
        reg(register_name::RAX),
        result_value(Status::Success, 0) as int,
    ).insert(reg(register_name::RDX), dispatch_outcome::HALTED.0 as int)
}

/// The CPL of a VP with registers `regs` (`hypercall::cpl`): SS.DPL, bits 6:5 of SS's attributes,
/// which the TLFS segment format holds at bit 112.
pub open spec fn cpl(regs: Regs) -> nat {
    field(reg_value(regs, reg(register_name::SS)) as nat, 117, 4)
}

/// The width, in bits, of the guest-physical addresses that hv maps for a child, as the limits
/// leaf reports it: hv-abi's `discovery::GUEST_WIDTH`, 48, since hv maps a child's memory with
/// 4-level EPT.
#[verifier::opaque]
pub open spec fn guest_width() -> nat {
    discovery::GUEST_WIDTH as nat
}

/// hv maps a child's guest frames below 2^36.
pub proof fn lemma_max_gfn()
    ensures
        crate::hypercall::memory::max_gfn() == 0x10_0000_0000,
{
    reveal(crate::hypercall::memory::max_gfn);
    reveal(guest_width);
    vstd::arithmetic::power2::lemma2_to64_rest();
}

/// What CPUID leaf and subleaf `query` returns to a child on hv's CPUs before hv's own choices
/// (`cpu_support`): a table that hv's glue fills once at boot from the boot CPU's results, for
/// leaves 0, 1, 7 (subleaves 0 to 2), 0Dh (subleaves 0 and 1, the components' being
/// `xsave::layout`), 8000_0001h, 8000_0007h, and 8000_0008h, and that every CPU reads. It holds
/// the fields that hv's CPUs agree on, their features and XSAVE layout: the fields that identify
/// a CPU or its topology (leaf 1's EAX and EBX, and 8000_0008h's ECX) are zeros, as is 0Dh's EBX
/// in subleaves 0 and 1, which follows XCR0 and IA32_XSS. It leaves out the instructions that
/// hv's CPUs can't let a child run natively (RDTSCP and RDPID, INVPCID, and XSAVES and XRSTORS,
/// as their VM-execution controls allow), XSAVES and XRSTORS where a CPU may lose the XMM registers
/// in XSAVES (AMD's erratum 1386), RDSEED where a CPU may report success for a number that isn't
/// random, and IBPB (leaf 7's EDX[26] and 8000_0008h's EBX[12]) where a CPU lacks the IBPB that
/// hv's mitigations take. Every other leaf is zeros.
#[verifier::opaque]
pub open spec fn host_cpuid(query: (nat, nat)) -> (nat, nat, nat, nat) {
    arbitrary::<spec_fn((nat, nat)) -> (nat, nat, nat, nat)>()(query)
}

/// Whether hv's CPUs reserve IA32_STAR's bits 31:0: Intel 64 processors do, and WRMSR raises #GP
/// on them, while AMD's take them as legacy mode's SYSCALL target EIP (APM Vol. 2, 6.1.1). So the
/// rule goes with hv's backend, reserved under VMX and not under SVM, and hv's glue fixes it at
/// boot. It's the rule by which DispatchVp checks a VP's switched MSRs (hv-vp's
/// `exits::MsrRules`), and the set calls check STAR by it too (`registers::valid`), so that a VMM
/// can set a VP's STAR back to any value that hv read from it. The model leaves it open.
#[verifier::opaque]
pub open spec fn star_low_reserved() -> bool {
    arbitrary()
}

/// The feature bits of CPUID leaf `leaf` and subleaf `subleaf` that hv offers a child, in EAX,
/// EBX, ECX, and EDX: hv-abi's `policy::child_features`, an allowlist among `feature_bits`, since
/// a feature stays hidden until hv supports its state
/// (docs/architecture/partitions-and-world-switch.md, "The v0 feature set"), so a new CPU's
/// features never reach a child unreviewed. hv-abi's `LEAF_*_OFFERED` say what each leaf offers
/// and holds back, and the model takes them as they are.
pub open spec fn child_features(leaf: nat, subleaf: nat) -> [u32; 4] {
    if leaf == 1 {
        LEAF_1_OFFERED
    } else if leaf == 7 && subleaf == 0 {
        LEAF_7_0_OFFERED
    } else if leaf == 7 && subleaf == 1 {
        LEAF_7_1_OFFERED
    } else if leaf == 7 && subleaf == 2 {
        LEAF_7_2_OFFERED
    } else if leaf == 0x8000_0001 {
        LEAF_8000_0001_OFFERED
    } else if leaf == 0x8000_0007 {
        LEAF_8000_0007_OFFERED
    } else if leaf == 0x8000_0008 {
        LEAF_8000_0008_OFFERED
    } else {
        [0u32, 0, 0, 0]
    }
}

/// The feature bits of CPUID leaf `leaf` that hv's own local APIC gives a stage B partition's VPs,
/// in EAX, EBX, ECX, and EDX: hv-abi's `policy::LEAF_1_APIC`, TSC-deadline mode, for leaf 1, and
/// none for any other leaf. They aren't the CPU's, so `cpu_support` never reports them, but a
/// child's CPUID table may set them on every host (`leaf_supported`), in a stage B partition only
/// (`hypercall::vp::cpuid_allowed_in`).
pub open spec fn apic_features(leaf: nat) -> [u32; 4] {
    if leaf == 1 {
        hv_abi_verus::policy::LEAF_1_APIC
    } else {
        [0u32, 0, 0, 0]
    }
}

/// `result` for `key` sets a feature of hv's own local APIC (`apic_features`), which only a stage
/// B partition's VPs have (`hypercall::vp::cpuid_allowed_in`).
#[verifier::opaque]
pub open spec fn has_apic_features(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    let apic = apic_features(key.leaf)@;
    ||| result.0 as u32 & apic[0] != 0
    ||| result.1 as u32 & apic[1] != 0
    ||| result.2 as u32 & apic[2] != 0
    ||| result.3 as u32 & apic[3] != 0
}

/// What hv can virtualize for CPUID leaf and subleaf `query` outside the hypervisor range
/// (`hypercall::supported_cpuid`): the CPU's results (`host_cpuid`), limited to what hv offers a
/// child. Leaf 0Dh keeps the CPU's XSAVE layout for the components that a child may enable
/// (`xsave::CHILD_XSTATE`): subleaf 0 reports those components, and the most bytes that XSAVE
/// needs, subleaf 1 the CPU's XSAVE instructions but XFD and no supervisor component, the
/// subleaves of those components the CPU's layout (`xsave::layout`), and every other subleaf
/// zeros (`xsave::leaf_0d_supported`). Leaf 8000_0008h reports its address widths
/// (`leaf_supported`). Every other leaf reports the feature bits that hv offers
/// (`child_features`) and zeros elsewhere: the signature, the topology, the caches, and the rest
/// are the VMM's.
#[verifier::opaque]
pub open spec fn cpu_support(query: (nat, nat)) -> (nat, nat, nat, nat) {
    let (leaf, subleaf) = query;
    let host = host_cpuid(query);
    let (a, b, c, d) = (host.0 as u32, host.1 as u32, host.2 as u32, host.3 as u32);
    if leaf == 0xd {
        if subleaf == 0 {
            ((a as u64 & xsave::CHILD_XSTATE) as nat, 0, c as nat, 0)
        } else if subleaf == 1 {
            ((a & 0xf) as nat, 0, 0, 0)
        } else if subleaf <= xsave::LAST_COMPONENT && xsave::has(xsave::CHILD_XSTATE, subleaf) {
            xsave::layout(subleaf)
        } else {
            (0, 0, 0, 0)
        }
    } else {
        let offered = child_features(leaf, subleaf);
        let widths: u32 = if leaf == 0x8000_0008 {
            0xffff
        } else {
            0
        };
        (
            (a & (offered[0] | widths)) as nat,
            (b & offered[1]) as nat,
            (c & offered[2]) as nat,
            (d & offered[3]) as nat,
        )
    }
}

/// `result` for `key`, outside the hypervisor range, sets no feature that hv can't virtualize
/// there (`hypercall::vp::cpuid_allowed`): every feature bit it sets is set in
/// `hypercall::supported_cpuid`'s result, or is one of hv's own local APIC (`apic_features`), and
/// its XSAVE components are ones that hv switches. Leaf 0Dh keeps the XSAVE area's layout the
/// CPU's (`xsave::leaf_0d_supported`).
#[verifier::opaque]
pub open spec fn features_supported(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    if key.leaf == 0xd {
        xsave::leaf_0d_supported(key, result)
    } else {
        leaf_supported(key, result)
    }
}

/// The feature bits of CPUID leaf `leaf` and subleaf `subleaf`, in EAX, EBX, ECX, and EDX: hv-abi's
/// `policy::feature_bits`. A child's CPUID table may set one only where `cpu_support` does, or
/// where hv's own local APIC has it (`apic_features`). Leaf 0Dh has none, since
/// `xsave::leaf_0d_supported` covers it, and neither has any leaf that hv-abi doesn't list.
pub open spec fn feature_bits(leaf: nat, subleaf: nat) -> [u32; 4] {
    if leaf == 1 {
        LEAF_1_FEATURES
    } else if leaf == 7 && subleaf == 0 {
        LEAF_7_0_FEATURES
    } else if leaf == 7 {
        LEAF_7_N_FEATURES
    } else if leaf == 0x8000_0001 {
        LEAF_8000_0001_FEATURES
    } else if leaf == 0x8000_0007 {
        LEAF_8000_0007_FEATURES
    } else if leaf == 0x8000_0008 {
        LEAF_8000_0008_FEATURES
    } else {
        [0u32, 0, 0, 0]
    }
}

/// `features_supported` for a leaf other than 0Dh, as hv-abi's `policy::CallCode::SET_VP_CPUID`
/// states it. An entry for leaf 7 names its subleaf. Every feature bit (`feature_bits`) that
/// `result` sets, `cpu_support` sets for the entry's subleaf, or for subleaf 0 if the entry answers
/// every subleaf, unless it's one of hv's own local APIC (`apic_features`), which a table may set
/// on every host. Leaf 8000_0008h's physical and linear address widths, EAX's bits 7:0 and 15:8,
/// are at most `cpu_support`'s. Every other bit is free.
#[verifier::opaque]
pub open spec fn leaf_supported(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    let subleaf = match key.subleaf {
        Some(subleaf) => subleaf,
        None => 0,
    };
    let bits = feature_bits(key.leaf, subleaf)@;
    let cpu = cpu_support((key.leaf, subleaf));
    let apic = apic_features(key.leaf)@;
    &&& key.leaf == 7 ==> key.subleaf is Some
    &&& result.0 as u32 & bits[0] & !(cpu.0 as u32 | apic[0]) == 0
    &&& result.1 as u32 & bits[1] & !(cpu.1 as u32 | apic[1]) == 0
    &&& result.2 as u32 & bits[2] & !(cpu.2 as u32 | apic[2]) == 0
    &&& result.3 as u32 & bits[3] & !(cpu.3 as u32 | apic[3]) == 0
    &&& key.leaf == 0x8000_0008 ==> {
        &&& result.0 % 0x100 <= cpu.0 % 0x100
        &&& result.0 / 0x100 % 0x100 <= cpu.0 / 0x100 % 0x100
    }
}

/// A VMM may set a leaf's entry to what `GET_SUPPORTED_CPUID` reports for it
/// (`hypercall::supported_cpuid`), outside leaf 0Dh, if it names the subleaf where leaf 7 needs
/// one.
pub proof fn lemma_supported_allowed(key: CpuidKey)
    requires
        key.leaf != 0xd,
        key.leaf == 7 ==> key.subleaf is Some,
    ensures
        ({
            let subleaf = match key.subleaf {
                Some(subleaf) => subleaf,
                None => 0,
            };
            leaf_supported(key, cpu_support((key.leaf, subleaf)))
        }),
{
    reveal(leaf_supported);
    assert(forall|x: u32, m: u32, a: u32| #[trigger] (x & m & !(x | a)) == 0) by (bit_vector);
}

/// Every feature bit that hv offers a child (`child_features`) is one that hv-abi lists
/// (`feature_bits`). The literals are hv-abi's values, so a change to an allowlist there fails this
/// proof until they follow it.
pub proof fn lemma_child_features_within(leaf: nat, subleaf: nat)
    ensures
        ({
            let (offered, bits) = (child_features(leaf, subleaf), feature_bits(leaf, subleaf));
            &&& offered[0] & !bits[0] == 0
            &&& offered[1] & !bits[1] == 0
            &&& offered[2] & !bits[2] == 0
            &&& offered[3] & !bits[3] == 0
        }),
{
    assert(0u32 & !0u32 == 0 && 0u32 & !0xffff_ffffu32 == 0) by (bit_vector);
    if leaf == 1 {
        assert(0x76fa_3203u32 & !0x77ff_ffffu32 == 0 && 0x1f8b_fbffu32 & !0xffff_ffffu32 == 0)
            by (bit_vector);
    } else if leaf == 7 && subleaf == 0 {
        assert(0xfdbf_2ff9u32 & !0xffff_ffffu32 == 0 && 0x1a41_5f4fu32 & !0xffff_ffefu32 == 0
            && 0x8c81_4d1cu32 & !0xffff_ffffu32 == 0) by (bit_vector);
    } else if leaf == 7 {
        assert(0x0480_1cf0u32 & !0xffff_ffffu32 == 0 && 0x4430u32 & !0xffff_ffffu32 == 0 && 0x3fu32
            & !0xffff_ffffu32 == 0) by (bit_vector);
    } else if leaf == 0x8000_0001 {
        assert(0x121u32 & !0xffff_ffffu32 == 0 && 0x2c10_0800u32 & !0xffff_ffffu32 == 0)
            by (bit_vector);
    } else if leaf == 0x8000_0007 {
        assert(0x100u32 & !0xffff_ffffu32 == 0) by (bit_vector);
    } else if leaf == 0x8000_0008 {
        assert(0x750f_d200u32 & !0xffff_ffffu32 == 0) by (bit_vector);
    }
}

/// The registers that hold only zero in v0: the internal activity state and the TSC deadline,
/// which the VMM keeps itself, pending event 1, since an exception's event fits in pending event 0,
/// and the CET registers (S_CET, SSP, and the interrupt SSP table address, #786), since children
/// don't see CET.
pub open spec fn zero_only(id: RegId) -> bool {
    ||| id == reg(register_name::INTERNAL_ACTIVITY_STATE)
    ||| id == reg(register_name::TSC_DEADLINE)
    ||| id == reg(register_name::PENDING_EVENT1)
    ||| id == reg(register_name::S_CET)
    ||| id == reg(register_name::SSP)
    ||| id == reg(register_name::INTERRUPT_SSP_TABLE_ADDR)
}

/// Whether register `id` of VP `v` may hold `value` (`hypercall::vp::values_valid`): zero for the
/// registers that hold only zero in v0 (`zero_only`), and otherwise the values that
/// `register_value_valid` allows for the VP's CPUID table. Nothing else of the VP matters, so a
/// call that checks all its values before it writes any gets the same answers whatever it writes
/// first.
pub open spec fn value_valid(v: Vp, id: RegId, value: int) -> bool {
    if zero_only(id) {
        value == 0
    } else {
        register_value_valid(v.cpuid, id, value)
    }
}

/// Whether register `id` may hold `value` on its own, for a VP with CPUID table `cpuid`: it fits
/// the register's format, sets no reserved bit, and uses only features that the table reports
/// (`registers::valid`). The checks that tie registers together wait for DispatchVp
/// (`hypercall::vp::state_valid`).
#[verifier::opaque]
pub open spec fn register_value_valid(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    id: RegId,
    value: int,
) -> bool {
    registers::valid(cpuid, id, value)
}

/// EAX, EBX, ECX, and EDX of hv's discovery leaf `leaf` (`exit::discovery`), whatever the subleaf,
/// on `platform`: the limits leaf reports the partition cap that hv set at boot, the root's
/// included, and the TSC frequency leaf the frequency that hv calibrated then. The features leaf
/// reports the held events' registers (`held`), and stage B with its timers' frequency and its
/// latches' register (`latched`) where hv runs it, and the root may make every call. The fast-path
/// leaf reports the enlightenments' fast paths that hv has, and an hv that has any reports it as
/// its highest leaf.
pub open spec fn discovery(platform: Platform, leaf: nat) -> (nat, nat, nat, nat) {
    if leaf == discovery::LEAF_VENDOR as nat {
        (
            if platform.fast_paths == 0 {
                discovery::LEAF_MAX as nat
            } else {
                discovery::LEAF_FAST_PATHS as nat
            },
            discovery::SIGNATURE@[0] as nat,
            discovery::SIGNATURE@[1] as nat,
            discovery::SIGNATURE@[2] as nat,
        )
    } else if leaf == discovery::LEAF_VERSION as nat {
        (discovery::VERSION as nat, 0, 0, 0)
    } else if leaf == discovery::LEAF_FEATURES as nat {
        (
            discovery::features::HELD_EVENTS.0 as nat + if platform.apic {
                discovery::features::APIC.0 as nat + discovery::features::APIC_FREQUENCY.0 as nat
                    + discovery::features::LATCHED_INIT_SIPI.0 as nat
            } else {
                0
            },
            0,
            0,
            0,
        )
    } else if leaf == discovery::LEAF_PRIVILEGES as nat {
        (privileges::ROOT.0 as nat, 0, 0, 0)
    } else if leaf == discovery::LEAF_LIMITS as nat {
        (max_vps(), guest_width(), platform.partition_cap, 0)
    } else if leaf == discovery::LEAF_TSC_FREQUENCY as nat {
        (platform.tsc_frequency % pow2(32), platform.tsc_frequency / pow2(32), 0, 0)
    } else if leaf == discovery::LEAF_FAST_PATHS as nat {
        (platform.fast_paths, 0, 0, 0)
    } else {
        (0, 0, 0, 0)
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::register::{SegmentRegister, TableRegister};

    // `segment`'s and `table`'s bit positions.
    assert!(offset_of!(SegmentRegister, base) == 0 && offset_of!(SegmentRegister, limit) == 8);
    assert!(offset_of!(SegmentRegister, selector) == 12);
    assert!(offset_of!(SegmentRegister, attributes) == 14);
    assert!(offset_of!(TableRegister, limit) == 6 && offset_of!(TableRegister, base) == 8);
};
