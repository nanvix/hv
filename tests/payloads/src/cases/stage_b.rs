// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B child, whose VPs' local APICs hv keeps, each a vLAPIC (docs/abi.md, "Stage B: hv's
//! APIC for children"; `vlapic-hv`). The case builds one with two VPs, VP 0 in 64-bit mode and VP 1
//! waiting for a SIPI, and runs them on the BSP as hvdrv's run loop does: it dispatches the VPs
//! that a wake set names, and dispatches a halted VP again only once something woke it. It checks
//! that:
//! - a VP's accesses to IA32_APIC_BASE, its x2APIC MSRs, IA32_TSC_DEADLINE, and CR8 never exit to
//!   the VMM, and give its vLAPIC's values, and that the exit message shows CR8's class;
//! - VP 0's INIT to VP 1 ends VP 0's dispatch INTERRUPTED, with VP 1 in its wake set, and VP 1, its
//!   INIT taken, waits for a SIPI, HALTED; VP 0's SIPI does the same, and VP 1's next dispatch
//!   starts it in real mode at the SIPI's page.
//!
//! It skips while hv's discovery leaf 4000_0002h doesn't report stage B.

mod guest;

use hv_abi::discovery::{Features, LEAF_FEATURES};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::message::IoPortIntercept;
use hv_abi::partition::{CreatePartitionInput, Property};
use hv_abi::register::RegisterName;
use hv_abi::vp::{DispatchOutcome, WakeSet};

use self::guest::PORT;
use crate::child::{
    Pages, RunPage, dispatch, fast, set_cpuid, set_vp_registers, status, unmap, vp_register,
    withdraw,
};
use crate::harness::Harness;
use crate::hypercall::{self, Frames};
use crate::x86;

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VPs' control blocks, XSAVE areas, CPUID tables, and vLAPICs.
static POOL: Frames<32> = Frames::new();
/// The root pages that the case shares with hv and the child: its low page, which holds VP 1's
/// stack, its page tables, which map its first 2 MiB to themselves, its code page, and its data
/// page, each at the guest page of its index.
static SHARED: Pages<6> = Pages::new();
/// The run pages of VP 0 and VP 1.
static RUN: [RunPage; 2] = [RunPage::new(), RunPage::new()];

/// The pages of [`SHARED`]: the child maps the first [`MAPPED`], the low page first.
const PML4: usize = 1;
const PDPT: usize = 2;
const PD: usize = 3;
const CODE: usize = guest::CODE_PAGE as usize;
const DATA: usize = guest::DATA_PAGE as usize;
const MAPPED: usize = 6;
/// The page tables' entries: present and writable, and a 2 MiB page's, with PS too.
const TABLE: u64 = 0x3;
const LARGE: u64 = 0x83;
/// VP 0's 64-bit state: CR0 (PE, ET, NE, and PG), CR4 (PAE), EFER (LME and LMA), and CS, a 64-bit
/// code segment of selector 8, base 0, and limit 4 GiB; and CPUID.80000001H:EDX.LM, which its
/// table reports so that its EFER may set LME and LMA.
const LONG_CR0: u64 = 0x8000_0031;
const LONG_CR4: u64 = 0x20;
const LONG_EFER: u64 = 0x500;
const LONG_CS: u64 = 0xffff_ffff | 8 << 32 | 0xa09b << 48;
const LONG_MODE: u32 = 1 << 29;
/// The internal activity state that has VP 1 wait for a SIPI.
const WAITS_FOR_SIPI: u64 = 1;
/// VP 0's APIC ID, which no root CPU has, since hv gives its root x2APIC IDs below 255: an ID
/// that VP 0 reads as this one is its vLAPIC's.
const VP0_ID: u64 = 0x2a5;
/// What VP 1 starts with in RBX and CR8, which INIT resets to 0: the vLAPIC's TPR goes back to its
/// power-up value.
const MARKER: u64 = 0x5a5a_5a5a;
const CLASS: u64 = 7;
/// The child's TSC offset, which moves the run page's deadline, in the root's TSC, away from the
/// guest's, and leaves the guest's TSC far from wrapping.
const OFFSET: u64 = 1 << 40;

pub fn run(h: &mut Harness) {
    let what = "a stage B child's VPs keep their APICs in hv";
    if !hypercall::ready(h, what) {
        return;
    }
    if x86::cpuid(LEAF_FEATURES, 0).eax & Features::APIC.0 == 0 {
        h.skip(
            what,
            "hv's discovery leaf 4000_0002h doesn't report stage B",
        );
        return;
    }
    let (child, built) = setup(h);
    if let Some(child) = child.filter(|_| built) {
        accesses(h, child);
        init_sipi(h, child);
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h, &POOL),
    }
}

/// Builds the child: deposits [`POOL`], creates a stage B child with the TSC offset [`OFFSET`],
/// creates VP 0 in 64-bit mode at its code, and VP 1 waiting for a SIPI, writes and maps the
/// child's pages, and finalizes it. Returns the child, if it exists, and whether every step
/// succeeded.
fn setup(h: &mut Harness) -> (Option<u64>, bool) {
    let frames: [u64; 32] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    let (deposited, _) = unsafe { hypercall::deposit(0, &frames) };
    let child = hypercall::create(CreatePartitionInput::FLAG_APIC);
    h.check(
        "CreatePartition creates a stage B child",
        deposited == Status::SUCCESS && child.is_ok(),
    );
    let Ok(child) = child else {
        return (None, false);
    };
    let input = [child, u64::from(Property::TSC_OFFSET.0), OFFSET];
    // SAFETY: SetPartitionProperty writes none of the root's memory.
    let offset = status(unsafe {
        hypercall::paged(Control::simple(CallCode::SET_PARTITION_PROPERTY), input)
    });
    let created = RUN[0].create_vp(child, 0) == Status::SUCCESS
        && RUN[1].create_vp(child, 1) == Status::SUCCESS;
    let long = [
        (RegisterName::INITIAL_APIC_ID, VP0_ID, 0),
        (RegisterName::CR0, LONG_CR0, 0),
        (RegisterName::CR3, (PML4 as u64) << 12, 0),
        (RegisterName::CR4, LONG_CR4, 0),
        (RegisterName::EFER, LONG_EFER, 0),
        (RegisterName::CS, 0, LONG_CS),
        (RegisterName::RIP, (CODE << 12 | guest::vp0()) as u64, 0),
    ];
    let vp0 = set_cpuid(child, 0, &[[0x8000_0001, 0, 0, 0, 0, LONG_MODE]]) == Status::SUCCESS
        && set_vp_registers(child, 0, &long) == Status::SUCCESS;
    let sipi = [
        (RegisterName::INTERNAL_ACTIVITY_STATE, WAITS_FOR_SIPI, 0),
        (RegisterName::RBX, MARKER, 0),
        (RegisterName::CR8, CLASS, 0),
    ];
    let vp1 = set_vp_registers(child, 1, &sipi) == Status::SUCCESS;
    h.check(
        "the child gets its TSC offset, and two VPs: VP 0 in 64-bit mode, and VP 1 waiting for a \
         SIPI",
        offset == Status::SUCCESS && created && vp0 && vp1,
    );
    let written = write_pages();
    let all = Access::READ.0 | Access::WRITE.0 | Access::EXECUTE.0;
    let mapped = (0..MAPPED).all(|i| SHARED.map(child, i as u64, i, all) == Status::SUCCESS);
    let finalized = status(fast(CallCode::FINALIZE_PARTITION, child, 0));
    h.check(
        "MapGpaPages maps the child's pages, and FinalizePartition ends its setup",
        written && mapped && finalized == Status::SUCCESS,
    );
    let built = deposited == Status::SUCCESS
        && offset == Status::SUCCESS
        && created
        && vp0
        && vp1
        && written
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// Writes the child's pages: the page tables and the code. Returns whether the code fits its page.
fn write_pages() -> bool {
    SHARED.write(PML4, (0, ((PDPT as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PDPT, (0, ((PD as u64) << 12 | TABLE).to_le_bytes()));
    SHARED.write(PD, (0, LARGE.to_le_bytes()));
    let code = guest::code();
    if code.len() > PAGE_SIZE {
        return false;
    }
    for (k, &byte) in code.iter().enumerate() {
        SHARED.write(CODE, (k, [byte]));
    }
    true
}

/// VP 0 enters x2APIC mode through IA32_APIC_BASE, enables its APIC, writes the TPR and reads
/// CR8, writes CR8 and reads the TPR, reads its ID, its version, and IA32_APIC_BASE, and writes
/// IA32_TSC_DEADLINE outside TSC-deadline mode, then reads it, then writes the port: that OUT is its
/// first exit, which shows CR8's class.
fn accesses(h: &mut Harness, child: u64) {
    let outcome = dispatch(child, 0);
    let io = RUN[0].io();
    h.check(
        "a stage B VP's RDMSR and WRMSR of IA32_APIC_BASE, its x2APIC MSRs, and \
         IA32_TSC_DEADLINE, and its MOVs to and from CR8, run in hv without an exit to the VMM",
        outcome == Ok(DispatchOutcome::EXIT) && RUN[0].complete(PORT, 2).is_some(),
    );
    let read = [
        guest::CR8,
        guest::TPR,
        guest::ID,
        guest::VERSION,
        guest::BASE,
        guest::TSC_DEADLINE,
    ]
    .map(slot);
    h.check(
        format_args!(
            "the VP reads its vLAPIC: CR8 as the TPR's class and the TPR as CR8's, the APIC ID that \
             SetVpRegisters gave it, version 0005_0014h, x2APIC mode, and IA32_TSC_DEADLINE 0 \
             after a write outside TSC-deadline mode ({read:x?})"
        ),
        read == [2, 0x50, VP0_ID, 0x0005_0014, 0xfee0_0d00, 0],
    );
    h.check(
        "the exit message shows the class that the VP's CR8 holds",
        io.is_some_and(|io| io.header.instruction_length_and_cr8 >> 4 == 5),
    );
}

/// VP 0 sends VP 1 INIT, then the SIPI to the code page, and VP 1 starts there.
fn init_sipi(h: &mut Harness, child: u64) {
    h.check(
        "a VP's INIT to a VP that waits for a SIPI ends the sender's dispatch INTERRUPTED, with \
         the receiver in its wake set",
        woke(child),
    );
    let seeded = [RegisterName::RBX, RegisterName::CR8];
    // The INIT waits, latched, until VP 1's next dispatch takes it.
    let before = seeded.map(|name| vp_register(child, 1, name));
    let halted = dispatch(child, 1) == Ok(DispatchOutcome::HALTED);
    let after = seeded.map(|name| vp_register(child, 1, name));
    h.check(
        "the receiver's next dispatch takes the INIT, which zeroes its RBX and its vLAPIC's TPR, \
         after which it waits for a SIPI: HALTED",
        before == [Ok(MARKER), Ok(CLASS)] && halted && after == [Ok(0), Ok(0)],
    );
    h.check(
        "the sender's SIPI to it ends the sender's dispatch the same way",
        woke(child),
    );
    let outcome = dispatch(child, 1);
    let io = RUN[1].io();
    let at = |io: &IoPortIntercept| {
        let cs = io.header.cs;
        (cs.selector, cs.base, io.header.rip, io.rax & 0xffff)
    };
    let code = (CODE << 8) as u64;
    h.check(
        "the SIPI starts the receiver at its next dispatch, in real mode at the SIPI's page",
        outcome == Ok(DispatchOutcome::EXIT)
            && io.as_ref().map(at) == Some((code as u16, code << 4, 2, code))
            && RUN[1].complete(PORT, 2).is_some(),
    );
}

/// Deletes the VPs, unmaps the child's pages, deletes the child, and withdraws the pool's pages.
fn teardown(h: &mut Harness, child: u64) {
    let deleted = [0, 1]
        .into_iter()
        .all(|vp| status(fast(CallCode::DELETE_VP, child, vp)) == Status::SUCCESS);
    h.check("DeleteVp deletes the idle VPs", deleted);
    let unmapped = (0..MAPPED as u64).all(|page| unmap(child, page) == Status::SUCCESS);
    h.check("UnmapGpaPages unmaps the child's pages", unmapped);
    let gone = status(fast(CallCode::DELETE_PARTITION, child, 0));
    h.check("DeletePartition deletes the child", gone == Status::SUCCESS);
    withdraw(h, &POOL);
}

/// Whether VP 0's next dispatch, which sends VP 1 an IPI, ends INTERRUPTED with VP 1 alone in its
/// wake set.
fn woke(child: u64) -> bool {
    dispatch(child, 0) == Ok(DispatchOutcome::INTERRUPTED) && RUN[0].control().wake == only(1)
}

/// The wake set that names VP `vp` alone.
fn only(vp: usize) -> WakeSet {
    let mut wake = WakeSet::default();
    wake.0[vp / 8] = 1 << (vp % 8);
    wake
}

/// The data page's slot at byte `at`.
fn slot(at: usize) -> u64 {
    // SAFETY: the page is the case's, and no VP runs now.
    unsafe { SHARED.page(DATA).add(at).cast::<u64>().read_volatile() }
}
