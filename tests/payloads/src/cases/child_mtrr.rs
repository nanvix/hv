// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's MTRRs, the enlightenments' fast path 5 (docs/abi.md, "The MTRRs";
//! `hyperv-enlightenments`): a child whose VMM puts the fast path's 30 MSRs in its MSR policy has hv
//! answer them. The case builds such a child, with one VP whose CPUID table reports the MTRRs, and
//! checks that:
//! - the VP's read of `IA32_MTRRCAP` returns 508h, and its writes of `IA32_MTRR_DEF_TYPE` and
//!   `IA32_MTRR_PHYSMASK1` read back, without an exit to the VMM, and GetVpRegisters reads them as
//!   the VP wrote them;
//! - its read of AMD's `SYSCFG` returns 0 where hv runs children under SVM, and raises #GP under
//!   VMX;
//! - its write of an undefined memory type to `IA32_MTRR_DEF_TYPE` raises #GP and changes nothing,
//!   and its writes of `IA32_MTRRCAP` and `SYSCFG` raise #GP on both backends;
//! - its read of `IA32_MTRR_DEF_TYPE` returns the value that SetVpRegisters set.
//!
//! The VP's code is a `wrmsr` and a `rdmsr`, which writes the value that it reads to a port. Each
//! check enters it at either, with the MSR and the value in the VP's registers; the first enters
//! through the reset vector, whose jump gives CS a base of 0. A read that enters at the `rdmsr`
//! starts from a sentinel in EDX:EAX that no MSR here reads as, so it passes only if the `rdmsr`
//! writes the value. A read-back, right after the VP's own `wrmsr`, starts from the value written,
//! so each MSR that the case reads back is read from the sentinel too. Where hv would wrongly let
//! an instruction through, the code goes on to write to the port rather than spin, so the dispatch
//! ends and the check fails. A write that hv must refuse runs a `wrmsr` of its own instead, which
//! an OUT that reports the write as taken follows at once: no later instruction's #GP, such as a
//! `rdmsr` of `SYSCFG` under VMX, can pass for the write's.
//!
//! On the KVM lanes, these are hv's answers: the writes of `IA32_MTRR_DEF_TYPE` and
//! `IA32_MTRR_PHYSMASK1`, which the root's GetVpRegisters sees; their reads, each from the
//! sentinel, `IA32_MTRR_DEF_TYPE`'s returning the value that SetVpRegisters set and
//! `IA32_MTRR_PHYSMASK1`'s the value written; the refused write of type 2; and every access to
//! `SYSCFG` under VMX, which exits to hv whatever the bitmaps hold, since C001_0010h is outside
//! VMX's MSR-bitmap ranges. They don't show it for `IA32_MTRRCAP`'s read and write, or for
//! `SYSCFG` under SVM: a native access under KVM gives the same results, 508h and 0 for the reads
//! and, by KVM's default, #GP for the writes. Those checks show that the `rdmsr` wrote the value,
//! or the `wrmsr` faulted, without an exit to the VMM; that they reach hv rather than run natively
//! rests on verification (hv-vp's `switch::proofs::lemma_policy_exits`).

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::memory::Access;
use hv_abi::register::RegisterName;
use hv_abi::vp::DispatchOutcome;

use crate::child::{
    Pages, RunPage, dispatch, fast, register, set_cpuid, set_register, status, unmap, withdraw,
};
use crate::harness::Harness;
use crate::hypercall::{self, Frames};
use crate::x86;

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VP's control block, XSAVE area, and CPUID table.
static POOL: Frames<POOL_PAGES> = Frames::new();
const POOL_PAGES: usize = 32;

/// The root pages that the case shares with hv and the child: the child's low page and its reset
/// page.
static SHARED: Pages<2> = Pages::new();
/// The VP's run page.
static RUN: RunPage = RunPage::new();

/// The pages of [`SHARED`].
const LOW: usize = 0;
const RESET: usize = 1;

/// The guest pages of the low page, which holds the real-mode IVT, the handlers, the code, and the
/// stack, and of the reset page, which holds the jump to the code.
const LOW_PAGE: u64 = 0;
const RESET_PAGE: u64 = 0xf_ffff;

/// The fast path's bit in discovery's leaf 4000_0006h (hv-abi's `discovery::FastPaths::MTRRS`).
const LEAF_FAST_PATHS: u32 = 0x4000_0006;
const MTRRS: u32 = 1 << 5;

/// The MSR policy's ranges: fast path 5's MSRs, hv-abi's `policy::MTRR_MSRS`: IA32_MTRRCAP, the
/// variable ranges' bases and masks, the fixed ranges, IA32_MTRR_DEF_TYPE, and SYSCFG.
const POLICY: [(u64, u64); 7] = [
    (0xfe, 0xfe),
    (0x200, 0x20f),
    (0x250, 0x250),
    (0x258, 0x259),
    (0x268, 0x26f),
    (0x2ff, 0x2ff),
    (0xc001_0010, 0xc001_0010),
];

/// The VP's CPUID leaf 1: the MTRRs (EDX bit 12), and no other feature. Without them, every MTRR
/// takes only 0. Without leaf 8000_0008h, the VP's physical addresses have 36 bits.
const LEAF_1: [u32; 6] = [1, 0, 0, 0, 0, 1 << 12];

/// The MSRs that the VP reads and writes.
const MTRRCAP_MSR: u64 = 0xfe;
const PHYSMASK1_MSR: u64 = 0x203;
const DEF_TYPE_MSR: u64 = 0x2ff;
const SYSCFG_MSR: u64 = 0xc001_0010;

/// IA32_MTRRCAP as the VP reads it: 8 variable ranges, the fixed ranges, and write combining.
const MTRRCAP: u64 = 0x508;
/// The values that the VP writes: IA32_MTRR_DEF_TYPE with the MTRRs and the fixed ranges enabled
/// and write-back by default, IA32_MTRR_PHYSMASK1 for 1 GiB, valid, and IA32_MTRR_DEF_TYPE with
/// memory type 2, which the MTRRs don't take, by default; and the value that SetVpRegisters sets,
/// write-back by default with the fixed ranges disabled.
const DEF_TYPE: u64 = 0xc06;
const MASK1: u64 = 0xf_c000_0800;
const UNDEFINED_DEF_TYPE: u64 = 0xc02;
const SET_DEF_TYPE: u64 = 0x806;
/// What EDX:EAX holds when a read enters at the `rdmsr`, which no MSR here reads as: such a read
/// passes only if the `rdmsr` writes the value. A read-back starts from the value written instead.
const SENTINEL: u64 = 0xa5a5_a5a5_a5a5_a5a5;

/// The reset page's code at F000:F000, `jmp far 0000:0602`, and the reset vector at F000:FFF0,
/// `jmp near F000h`.
const JUMP: (usize, [u8; 5]) = (0, [0xea, 0x02, 0x06, 0x00, 0x00]);
const RESET_VECTOR: (usize, [u8; 3]) = (0xff0, [0xe9, 0x0d, 0xf0]);

/// The code at 0000:0600, `wrmsr`, then at 0000:0602, `rdmsr`, its value written as `out E9h, eax;
/// mov eax, edx; out E9h, eax`, low half first; then `out E9h, al; jmp $`.
const WRMSR_IP: u64 = 0x600;
const RDMSR_IP: u64 = 0x602;
const CODE: (usize, [u8; 17]) = (
    0x600,
    [
        0x0f, 0x30, // wrmsr
        0x0f, 0x32, // rdmsr
        0x66, 0xe7, 0xe9, // out e9h, eax
        0x66, 0x89, 0xd0, // mov eax, edx
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xe6, 0xe9, // out e9h, al
        0xeb, 0xfe, // jmp $
    ],
);
/// The code at 0000:0620 for a write that hv must refuse: `wrmsr`, then at once `mov al, AAh; out
/// E9h, al; jmp $`, which reports the write as taken, so that only the `wrmsr` can fault.
const REFUSED_IP: u64 = 0x620;
const REFUSED_CODE: (usize, [u8; 8]) = (
    0x620,
    [
        0x0f, 0x30, // wrmsr
        0xb0, 0xaa, // mov al, aah
        0xe6, 0xe9, // out e9h, al
        0xeb, 0xfe, // jmp $
    ],
);
/// The IVT's #GP entry, at linear address 34h, which points to its handler at 0000:0510, `mov al,
/// 0Dh; out E9h, al; jmp $`. Every other entry points to the stray handler at 0000:0520, `mov al,
/// FFh; out E9h, al; jmp $`, so that a vector that hv shouldn't raise shows rather than run the
/// IVT's zeros as code.
const GP_ENTRY: (usize, [u8; 4]) = (0x34, [0x10, 0x05, 0x00, 0x00]);
const STRAY_ENTRY: [u8; 4] = [0x20, 0x05, 0x00, 0x00];
const GP_HANDLER: (usize, [u8; 6]) = (0x510, [0xb0, 0x0d, 0xe6, 0xe9, 0xeb, 0xfe]);
const STRAY_HANDLER: (usize, [u8; 6]) = (0x520, [0xb0, 0xff, 0xe6, 0xe9, 0xeb, 0xfe]);
/// What the #GP handler writes to port E9h, and the IP of its OUT.
const GP_BYTE: u64 = 0x0d;
const GP_OUT_IP: u64 = 0x512;
/// The stack pointer: the low page's top. A #GP that the VP takes in real mode pushes FLAGS, CS,
/// and IP there.
const STACK: u64 = 0x1000;
/// The port that the code writes.
const PORT: u16 = 0xe9;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "a child's MTRRs") {
        return;
    }
    if x86::cpuid(LEAF_FAST_PATHS, 0).eax & MTRRS == 0 {
        h.skip(
            "a child's MTRRs",
            "hv doesn't report fast path 5, the MTRRs",
        );
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        answered(h, child);
        syscfg(h, child);
        refused(h, child);
        registers(h, child);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h, &POOL),
    }
}

/// Builds the child: deposits [`POOL`], creates the child, gives it an MSR policy of fast path 5's
/// MSRs, creates its VP 0, whose CPUID reports the MTRRs, writes and maps its pages, and finalizes
/// it. Returns the child, if it exists, and whether every step succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; POOL_PAGES] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    h.check(
        "DepositMemory gives hv's pool the pages for a child",
        deposited == Status::SUCCESS,
    );
    let child = hypercall::create(0);
    h.check("CreatePartition creates a child", child.is_ok());
    let Ok(child) = child else {
        return (None, false);
    };
    let ranges = POLICY.map(|(first, last)| first | last << 32);
    let header = [child, ranges.len() as u64];
    // SAFETY: SetMsrPolicy writes none of the root's memory.
    let policy = status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_MSR_POLICY),
            header.into_iter().chain(ranges),
        )
    });
    h.check(
        "SetMsrPolicy takes fast path 5's MSRs, the MTRRs, IA32_MTRRCAP, and SYSCFG",
        policy == Status::SUCCESS,
    );
    for vector in 0..256 {
        SHARED.write(LOW, (4 * vector, STRAY_ENTRY));
    }
    SHARED.write(LOW, GP_ENTRY);
    SHARED.write(LOW, GP_HANDLER);
    SHARED.write(LOW, STRAY_HANDLER);
    SHARED.write(LOW, CODE);
    SHARED.write(LOW, REFUSED_CODE);
    SHARED.write(RESET, JUMP);
    SHARED.write(RESET, RESET_VECTOR);
    let created = RUN.create_vp(child, 0);
    h.check(
        "CreateVp creates VP 0 in its reset state, with its run page",
        created == Status::SUCCESS,
    );
    let cpuid = set_cpuid(child, 0, &[LEAF_1]);
    h.check(
        "SetVpCpuid gives VP 0 a CPUID table that reports the MTRRs",
        cpuid == Status::SUCCESS,
    );
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = [(LOW_PAGE, LOW), (RESET_PAGE, RESET)]
        .into_iter()
        .all(|(page, i)| SHARED.map(child, page, i, all) == Status::SUCCESS);
    h.check(
        "MapGpaPages maps the child's low page and reset page",
        mapped,
    );
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "FinalizePartition ends the child's setup",
        finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && policy == Status::SUCCESS
        && created == Status::SUCCESS
        && cpuid == Status::SUCCESS
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// The VP's read of IA32_MTRRCAP, and its writes and reads of IA32_MTRR_DEF_TYPE and
/// IA32_MTRR_PHYSMASK1, don't exit to the VMM, and GetVpRegisters reads the two MTRRs as the VP
/// wrote them, which attributes the writes to hv. IA32_MTRRCAP's 508h shows only that the `rdmsr`
/// wrote it without an exit to the VMM: a native read under KVM gives the same value.
fn answered(h: &mut Harness, child: u64) {
    RUN.set_gp([
        (0, SENTINEL & 0xffff_ffff),
        (1, MTRRCAP_MSR),
        (2, SENTINEL >> 32),
        (4, STACK),
    ]);
    let cap = read(child);
    enter(DEF_TYPE_MSR, Some(DEF_TYPE));
    let def_type = read(child);
    enter(PHYSMASK1_MSR, Some(MASK1));
    let mask1 = read(child);
    // That read-back's `rdmsr` starts from the value written, so the mask is read once more, from
    // the sentinel.
    enter(PHYSMASK1_MSR, None);
    let again = read(child);
    h.check(
        format_args!(
            "a VP's read of IA32_MTRRCAP returns {MTRRCAP:#x}, and its writes of \
             IA32_MTRR_DEF_TYPE and IA32_MTRR_PHYSMASK1 read back, without an exit to the VMM \
             ({cap:x?}, {def_type:x?}, {mask1:x?}, {again:x?})"
        ),
        cap == Some(MTRRCAP)
            && def_type == Some(DEF_TYPE)
            && mask1 == Some(MASK1)
            && again == Some(MASK1),
    );
    let mask1 = RegisterName(RegisterName::MTRR_PHYS_MASK0.0 + 1);
    h.check(
        "GetVpRegisters reads IA32_MTRR_DEF_TYPE and IA32_MTRR_PHYSMASK1 as the VP wrote them",
        register(child, RegisterName::MTRR_DEF_TYPE) == Ok(DEF_TYPE)
            && register(child, mask1) == Ok(MASK1),
    );
}

/// The VP's read of SYSCFG returns 0 where hv runs children under SVM, on AMD's and Hygon's
/// processors, and raises #GP under VMX, on Intel's, as OpenVMM's backend answers it. The #GP
/// attributes the answer to hv; the 0 shows only that the `rdmsr` wrote it without an exit to the
/// VMM, since a native read under KVM gives the same value.
fn syscfg(h: &mut Harness, child: u64) {
    enter(SYSCFG_MSR, None);
    if x86::vmmcall() {
        h.check(
            "a VP's read of SYSCFG returns 0 under SVM",
            read(child) == Some(0),
        );
    } else {
        h.check("a VP's read of SYSCFG raises #GP under VMX", faulted(child));
    }
}

/// The VP's write of a memory type that the MTRRs don't take to IA32_MTRR_DEF_TYPE raises #GP, and
/// the MTRR keeps its value; and its writes of IA32_MTRRCAP and SYSCFG raise #GP on both backends,
/// even of the values that it reads: IA32_MTRRCAP's 508h, and SYSCFG's 0 under SVM, the one
/// backend where it reads SYSCFG. Each write runs [`REFUSED_CODE`], so that only the `wrmsr` can
/// raise the #GP that the check sees.
fn refused(h: &mut Harness, child: u64) {
    enter_refused(DEF_TYPE_MSR, UNDEFINED_DEF_TYPE);
    h.check(
        "a VP's write of an undefined memory type to IA32_MTRR_DEF_TYPE raises #GP and changes \
         nothing",
        faulted(child) && register(child, RegisterName::MTRR_DEF_TYPE) == Ok(DEF_TYPE),
    );
    enter_refused(MTRRCAP_MSR, MTRRCAP);
    h.check("a VP's write of IA32_MTRRCAP raises #GP", faulted(child));
    enter_refused(SYSCFG_MSR, 0);
    h.check("a VP's write of SYSCFG raises #GP", faulted(child));
}

/// SetVpRegisters sets IA32_MTRR_DEF_TYPE, and the VP's next read returns that value.
fn registers(h: &mut Harness, child: u64) {
    let set = set_register(child, RegisterName::MTRR_DEF_TYPE, SET_DEF_TYPE);
    enter(DEF_TYPE_MSR, None);
    h.check(
        "a VP's read of IA32_MTRR_DEF_TYPE returns the value that SetVpRegisters set",
        set == Status::SUCCESS && read(child) == Some(SET_DEF_TYPE),
    );
}

/// Deletes the VP, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = status(fast(CallCode::DELETE_VP, child, 0));
    h.check("DeleteVp deletes the idle VP", deleted == Status::SUCCESS);
    let unmapped = [LOW_PAGE, RESET_PAGE]
        .into_iter()
        .all(|page| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    withdraw(h, &POOL);
}

/// Whether the next dispatch ends at the #GP handler's write of [`GP_BYTE`].
fn faulted(child: u64) -> bool {
    dispatch(child, 0) == Ok(DispatchOutcome::EXIT)
        && RUN
            .port_write(PORT)
            .is_some_and(|(rip, rax, _)| rip == GP_OUT_IP && rax & 0xff == GP_BYTE)
}

/// The value that the code reads, which it writes to [`PORT`] with its next two OUTs, each of which
/// the VMM completes, or `None` if a dispatch ends otherwise.
fn read(child: u64) -> Option<u64> {
    let mut value = 0;
    for half in 0..2 {
        if dispatch(child, 0) != Ok(DispatchOutcome::EXIT) {
            return None;
        }
        // Only the code's `out e9h, eax` has three bytes, and a handler's or a fallback's
        // `out e9h, al` two.
        value |= RUN.complete(PORT, 3)? << (32 * half);
    }
    Some(value)
}

/// Enters the code at its `wrmsr`, with EDX:EAX = the value that `write` holds, if it holds one,
/// else at its `rdmsr`, with EDX:EAX = [`SENTINEL`]; with ECX = `msr` and RSP = [`STACK`] either
/// way.
fn enter(msr: u64, write: Option<u64>) {
    let ip = if write.is_some() { WRMSR_IP } else { RDMSR_IP };
    enter_at(ip, msr, write.unwrap_or(SENTINEL));
}

/// Enters [`REFUSED_CODE`] at its `wrmsr`, with ECX = `msr`, EDX:EAX = `value`, and RSP =
/// [`STACK`].
fn enter_refused(msr: u64, value: u64) {
    enter_at(REFUSED_IP, msr, value);
}

/// Enters the VP's code at `ip`, with ECX = `msr`, EDX:EAX = `value`, and RSP = [`STACK`].
fn enter_at(ip: u64, msr: u64, value: u64) {
    RUN.set_gp([
        (0, value & 0xffff_ffff),
        (1, msr),
        (2, value >> 32),
        (4, STACK),
    ]);
    RUN.set_rip(ip);
}
