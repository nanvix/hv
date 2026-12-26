// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B child, whose VPs' local APICs hv keeps, each a vLAPIC (docs/abi.md, "Stage B: hv's
//! APIC for children"; `vlapic-hv`). The case builds one with two VPs, VP 0 in 64-bit mode and VP 1
//! waiting for a SIPI, and runs them on the BSP as hvdrv's run loop does: it dispatches the VPs
//! that a wake set names, arms the run page's timer when hv asks, and dispatches a halted VP again
//! only once something woke it. It checks that:
//! - SetVpCpuid takes CPUID.01H:ECX's TSC-deadline mode for VP 1, whose timer runs in that mode,
//!   which hv's own local APIC has on every host;
//! - a VP's accesses to IA32_APIC_BASE, its x2APIC MSRs, IA32_TSC_DEADLINE, and CR8 never exit to
//!   the VMM, and give its vLAPIC's values, and that the exit message shows CR8's class;
//! - VP 0's INIT to VP 1 ends VP 0's dispatch INTERRUPTED, with VP 1 in its wake set, and VP 1, its
//!   INIT taken, waits for a SIPI, HALTED; VP 0's SIPI does the same, and VP 1's next dispatch
//!   starts it in real mode at the SIPI's page;
//! - a deadline that VP 1 sets while hvdrv's timer isn't armed ends its run INTERRUPTED; then
//!   `sti; hlt` with nothing pending ends its dispatch HALTED, with the deadline in the run page in
//!   the root's TSC, the guest's less the partition's TSC offset; a dispatch before the deadline
//!   finds VP 1 halted still; and a dispatch once the root's TSC has passed it injects the timer's
//!   vector;
//! - VP 0's fixed IPI to VP 1, which halts, ends VP 0's dispatch INTERRUPTED, with VP 1 in its wake
//!   set, and VP 1's next dispatch delivers it;
//! - GetVpState gives VP 1's `APIC` state as VP 1 set it, and SetVpState takes it with a vector
//!   added to its IRR, which GetVpState gives back and VP 1's next dispatch delivers;
//! - AssertInterrupt's fixed interrupt reaches a halted VP, and AssertVirtualInterrupt (0303h)
//!   names that VP in its wake set; the VP's next dispatch delivers each;
//! - hv ends the run of a VP that runs on another CPU for its events, the fixed IPI's,
//!   AssertInterrupt's, 0303h's, and a new TSC offset's, and for another VP's remote TLB flush
//!   (`kicks`);
//! - a VP that runs on another CPU, or halted there, takes another VP's INIT at its next dispatch,
//!   and the SIPI then starts it there; and an INIT and a SIPI that wait for a VP's next dispatch
//!   come back once a VMM saved and restored the VP (`init`);
//! - a VP's timer counts in its one-shot and periodic modes at the partition's `APIC_FREQUENCY`
//!   (`counts`);
//! - the root's own NMI, SIPI, and INIT reach the root on a CPU that runs a VP (`root`), and so do its
//!   interrupts, its NMI, and its INIT while another VP kicks that VP without end (`storm`).
//!
//! It skips while hv's discovery leaf 4000_0002h doesn't report stage B.

mod counts;
mod guest;
mod init;
mod kicks;
mod root;
mod storm;

use core::mem::offset_of;

use hv_abi::discovery::{Features, LEAF_FEATURES, LEAF_TSC_FREQUENCY};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::Access;
use hv_abi::partition::{CreatePartitionInput, Property};
use hv_abi::policy::{FAST_PATHS, LEAF_1_APIC, MSR_GUEST_OS_ID, MSR_HYPERCALL};
use hv_abi::register::RegisterName;
use hv_abi::vp::{DispatchOutcome, InterruptControllerState, StateType, WakeSet};

use self::guest::{ASSERTED, IPI, PORT, QUIET, TIMER, VECTORS, VIRTUAL};
use crate::child::{
    Pages, RunPage, dispatch, fast, set_cpuid, set_vp_registers, status, unmap, vp_register,
    withdraw,
};
use crate::harness::Harness;
use crate::hypercall::{self, Frames};
use crate::{time, x86};

/// The pages that the case deposits in hv's pool, for the child's metadata: its EPT tables, and
/// its VPs' control blocks, XSAVE areas, CPUID tables, and vLAPICs.
static POOL: Frames<32> = Frames::new();
/// The root pages that the case shares with hv and the child: its low page, which holds VP 1's
/// IVT and stack, its page tables, which map its first 2 MiB to themselves, its code page, its data
/// page, a second copy of its code page, for the SIPIs that start VP 1 elsewhere (`init`), and the
/// page that hv makes its hypercall page (`kicks`), each at the guest page of its index, then a
/// page for the `APIC` state, which the child doesn't map.
static SHARED: Pages<9> = Pages::new();
/// The run pages of VP 0 and VP 1.
static RUN: [RunPage; 2] = [RunPage::new(), RunPage::new()];

/// The pages of [`SHARED`]: the child maps the first [`MAPPED`].
const LOW: usize = 0;
const PML4: usize = 1;
const PDPT: usize = 2;
const PD: usize = 3;
const CODE: usize = guest::CODE_PAGE as usize;
const DATA: usize = guest::DATA_PAGE as usize;
const CODE_COPY: usize = 6;
const STATE: usize = 8;
const MAPPED: usize = 8;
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
/// The processor's signature, CPUID.01H:EAX, that VP 1's CPUID table reports. INIT leaves it in
/// RDX, where it can't pass for a register that INIT cleared.
const SIGNATURE: u32 = 0x1_2345;
/// The child's TSC offset, which moves the run page's deadline, in the root's TSC, away from the
/// guest's, and leaves the guest's TSC far from wrapping.
const OFFSET: u64 = 1 << 40;
/// The `APIC` state's size: TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 doublewords.
const APIC_STATE: u64 = size_of::<InterruptControllerState>() as u64;
/// The `APIC` state's doublewords that VP 1's own writes and ID give, with their values: the ID, 1;
/// the version; the LDR that x2APIC mode derives from the ID; the SVR; and the LVT's timer entry, in
/// TSC-deadline mode with the timer's vector. Then the IRR's first doubleword.
const KNOWN: [(usize, u32); 5] = [
    (offset_of!(InterruptControllerState, apic_id) / 4, 1),
    (
        offset_of!(InterruptControllerState, apic_version) / 4,
        0x0005_0014,
    ),
    (offset_of!(InterruptControllerState, apic_ldr) / 4, 2),
    (
        offset_of!(InterruptControllerState, apic_spurious) / 4,
        0x1ff,
    ),
    (
        offset_of!(InterruptControllerState, apic_lvt_timer) / 4,
        2 << 17 | TIMER as u32,
    ),
];
const IRR: usize = offset_of!(InterruptControllerState, apic_irr) / 4;
/// How many leads the timer check tries, each double the last, while a slow host makes its deadline
/// pass too soon: see [`timer`].
const LEADS: u32 = 4;
/// How long the BSP waits for the timer's deadline, in microseconds: the lead is 800 ms at most.
const DEADLINE_US: u64 = 5_000_000;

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
        timer(h, child);
        ipi(h, child);
        apic_state(h, child);
        asserts(h, child);
        kicks::run(h, child);
        init::run(h, child);
        counts::run(h, child);
        // A check of `root`'s that fails may leave its AP anywhere.
        if root::run(h, child) {
            storm::run(h, child);
        }
    }
    match child {
        Some(child) => teardown(h, child),
        // CreatePartition failed, but the pool still holds the deposit.
        None => withdraw(h, &POOL),
    }
}

/// Builds the child: deposits [`POOL`], creates a stage B child with the TSC offset [`OFFSET`] and
/// the APIC timers' frequency [`counts::RATE`], has hv serve its remote TLB flushes, creates VP 0 in
/// 64-bit mode at its code, and VP 1 waiting for a SIPI, with a CPUID table that reports
/// TSC-deadline mode and [`SIGNATURE`], writes and maps the child's pages, and finalizes it. Returns
/// the child, if it exists, and whether every step but VP 1's CPUID succeeded.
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
    let properties = set_property(child, Property::TSC_OFFSET, OFFSET) == Status::SUCCESS
        && set_property(child, Property::APIC_FREQUENCY, counts::RATE) == Status::SUCCESS;
    let flushes = serve_flushes(child);
    h.check(
        "SetMsrPolicy and SetHypercallPolicy have hv keep a stage B child's hypercall page and \
         serve its remote TLB flushes",
        flushes,
    );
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
    let deadline = set_cpuid(child, 1, &[[1, 0, SIGNATURE, 0, LEAF_1_APIC[2], 0]]);
    h.check(
        "SetVpCpuid takes CPUID.01H:ECX's TSC-deadline mode for a stage B VP, which hv's own local \
         APIC has on every host",
        deadline == Status::SUCCESS,
    );
    let sipi = [
        (RegisterName::INTERNAL_ACTIVITY_STATE, WAITS_FOR_SIPI, 0),
        (RegisterName::RBX, MARKER, 0),
        (RegisterName::CR8, CLASS, 0),
    ];
    let vp1 = set_vp_registers(child, 1, &sipi) == Status::SUCCESS;
    h.check(
        "the child gets its TSC offset, its APIC timers' frequency, and two VPs: VP 0 in 64-bit \
         mode, and VP 1 waiting for a SIPI",
        properties && created && vp0 && vp1,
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
        && properties
        && flushes
        && created
        && vp0
        && vp1
        && written
        && mapped
        && finalized == Status::SUCCESS;
    (Some(child), built)
}

/// SetPartitionProperty of the child's `property`, with `value`.
fn set_property(child: u64, property: Property, value: u64) -> Status {
    let input = [child, u64::from(property.0), value];
    // SAFETY: SetPartitionProperty writes none of the root's memory.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_PARTITION_PROPERTY), input) })
}

/// Gives the child an MSR policy of the hypercall page's two MSRs, fast path 0's, and a hypercall
/// policy of the flush's four codes, fast path 1's. Returns whether hv took both.
fn serve_flushes(child: u64) -> bool {
    let msrs = u64::from(MSR_GUEST_OS_ID) | u64::from(MSR_HYPERCALL) << 32;
    let codes = FAST_PATHS[1].hypercalls;
    let words = codes.iter().enumerate();
    let words = words.fold(0, |word, (k, code)| word | u64::from(code.0) << (16 * k));
    [
        (CallCode::SET_MSR_POLICY, [child, 1, msrs]),
        (
            CallCode::SET_HYPERCALL_POLICY,
            [child, codes.len() as u64, words],
        ),
    ]
    .into_iter()
    .all(|(code, input)| {
        // SAFETY: neither call writes any of the root's memory.
        let set = unsafe { hypercall::paged(Control::simple(code), input) };
        status(set) == Status::SUCCESS
    })
}

/// Writes the child's pages: the page tables, the code, twice, and VP 1's IVT entries for its
/// handlers. Returns whether the code fits its page.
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
        SHARED.write(CODE_COPY, (k, [byte]));
    }
    // A real-mode IVT entry: the handler's offset, then its segment, the code page's.
    let segment = (CODE << 8) as u16;
    let handlers = VECTORS
        .into_iter()
        .enumerate()
        .map(|(k, vector)| (vector, guest::handlers() + 4 * k));
    for (vector, offset) in handlers.chain([(QUIET, guest::quiet())]) {
        let entry = u32::from(segment) << 16 | u32::from(offset as u16);
        SHARED.write(LOW, (usize::from(vector) * 4, entry.to_le_bytes()));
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

/// VP 0 sends VP 1 INIT, then the SIPI to the code page, and VP 1 starts there. The DispatchVp at which
/// VP 1 takes the INIT leaves R8 as it was: the VP's index, 1, which is neither 0 nor the outcome, 2.
fn init_sipi(h: &mut Harness, child: u64) {
    h.check(
        "a VP's INIT to a VP that waits for a SIPI ends the sender's dispatch INTERRUPTED, with \
         the receiver in its wake set",
        woke(child),
    );
    let seeded = [RegisterName::RBX, RegisterName::CR8];
    // The INIT waits, latched, until VP 1's next dispatch takes it.
    let before = seeded.map(|name| vp_register(child, 1, name));
    let slept = fast(CallCode::DISPATCH_VP, child, 1);
    let halted = status(slept) == Status::SUCCESS
        && slept.is_ok_and(|regs| regs.rdx == DispatchOutcome::HALTED.0);
    let after = seeded.map(|name| vp_register(child, 1, name));
    h.check(
        "the receiver's next dispatch takes the INIT, which zeroes its RBX and its vLAPIC's TPR, \
         after which it waits for a SIPI: HALTED",
        before == [Ok(MARKER), Ok(CLASS)] && halted && after == [Ok(0), Ok(0)],
    );
    h.check(
        "a DispatchVp whose VP stays asleep returns HALTED in RDX, and leaves R8 as it was",
        halted && slept.is_ok_and(|regs| regs.r8 == 1),
    );
    h.check(
        "the sender's SIPI to it ends the sender's dispatch the same way",
        woke(child),
    );
    h.check(
        "the SIPI starts the receiver at its next dispatch, in real mode at the SIPI's page",
        started(dispatch(child, 1), CODE),
    );
}

/// VP 1 sets its timer's deadline, then halts with interrupts on, and the timer wakes it. Once VP 1
/// halted, the BSP dispatches it again at least half the lead before the deadline, as hvdrv does on
/// a spurious wake, which must find it halted still. Should the deadline pass, or come too close,
/// before the halt or that dispatch, as a slow nested host can make it, the BSP lets the timer fire,
/// and VP 1 sets its deadline again with double the lead, up to [`LEADS`] times. Only a timer that
/// fires before its deadline, or a host too slow for every lead, fails a check.
fn timer(h: &mut Harness, child: u64) {
    // About 100 ms of the TSC.
    let lead = (tsc_frequency() / 10).max(1 << 20);
    let mut rearmed = false;
    let mut halted = Err(hypercall::RAISED);
    let mut deadline = 0;
    let mut asleep = false;
    for k in 0..LEADS {
        if k > 0 && resume(child, guest::timer()) != Status::SUCCESS {
            break;
        }
        SHARED.write(DATA, (guest::DELAY, (lead << k).to_le_bytes()));
        // hvdrv has no timer armed for the VP.
        RUN[1].set_armed(0);
        let set = dispatch(child, 1);
        let control = RUN[1].control();
        rearmed = set == Ok(DispatchOutcome::INTERRUPTED)
            && control.wake == WakeSet::default()
            && control.deadline > 1;
        // As hvdrv arms its timer, which it doesn't for a deadline that has passed (1).
        RUN[1].set_armed(if control.deadline == 1 {
            0
        } else {
            control.deadline
        });
        halted = dispatch(child, 1);
        deadline = RUN[1].control().deadline;
        asleep = false;
        let early = if halted != Ok(DispatchOutcome::HALTED) || deadline <= 1 {
            // The timer fired before the halt, or right after it.
            fired(child, halted)
        } else if x86::rdtsc().saturating_add((lead << k) / 2) >= deadline {
            // Too close to the deadline for a dispatch before it.
            time::wait_for(DEADLINE_US, || x86::rdtsc() >= deadline)
                && fired(child, dispatch(child, 1))
        } else {
            let again = dispatch(child, 1);
            asleep = again == Ok(DispatchOutcome::HALTED) && RUN[1].control().deadline == deadline;
            // The timer may fire only once the deadline passed, which a slow host can make it do
            // before the dispatch returns.
            !asleep && x86::rdtsc() >= deadline && fired(child, again)
        };
        if !early {
            break;
        }
    }
    h.check(
        "a deadline that a VP sets while hvdrv's timer for it isn't armed ends its run \
         INTERRUPTED, with the deadline in the run page",
        rearmed,
    );
    h.check(
        "STI; HLT with nothing pending ends the dispatch HALTED, and the run page's deadline is \
         the timer's in the root's TSC: the guest's less the partition's TSC offset",
        halted == Ok(DispatchOutcome::HALTED)
            && deadline == slot(guest::DEADLINE).wrapping_sub(OFFSET),
    );
    h.check(
        "a dispatch before the deadline returns HALTED again, with the same deadline",
        asleep,
    );
    let passed = time::wait_for(DEADLINE_US, || x86::rdtsc() >= deadline);
    // Once the deadline passed, the case arms nothing, where hvdrv re-arms at the passed deadline.
    // hv expires a due timer before it compares the armed one, so to hv the two are the same.
    RUN[1].set_armed(0);
    h.check(
        "a dispatch once the root's TSC has passed the deadline injects the timer's vector",
        passed && delivered(child, TIMER),
    );
    h.check(
        "once the timer fired, the run page has no deadline",
        RUN[1].control().deadline == 0,
    );
}

/// VP 0's fixed IPI to VP 1, which halts.
fn ipi(h: &mut Harness, child: u64) {
    h.check(
        "a VP's fixed IPI to a halted VP ends the sender's dispatch INTERRUPTED, with the \
         receiver in its wake set",
        woke(child),
    );
    h.check(
        "the receiver's next dispatch delivers the IPI",
        delivered(child, IPI),
    );
}

/// GetVpState of VP 1's `APIC` state, which holds what VP 1 set; SetVpState of that state with the
/// fixed IPI's vector pending in its IRR, which GetVpState then gives back; and VP 1's next dispatch,
/// which delivers the vector.
fn apic_state(h: &mut Harness, child: u64) {
    let first = state(child, CallCode::GET_VP_STATE).then(read_state);
    let known = first.map(|s| KNOWN.map(|(k, _)| s[k]));
    h.check(
        format_args!(
            "GetVpState gives the VP's APIC state: its ID, version, LDR, SVR, and LVT timer entry \
             ({:x?})",
            known.unwrap_or_default()
        ),
        known == Some(KNOWN.map(|(_, value)| value)),
    );
    let pending = first.map(|mut s| {
        s[IRR + usize::from(IPI) / 32] |= 1 << (IPI % 32);
        s
    });
    let set = pending.is_some_and(|s| {
        write_state(&s);
        state(child, CallCode::SET_VP_STATE)
    });
    let second = state(child, CallCode::GET_VP_STATE).then(read_state);
    h.check(
        "SetVpState takes that state with a vector added to its IRR, which GetVpState then gives \
         back",
        set && second == pending,
    );
    h.check(
        "the VP's next dispatch delivers the vector that its IRR holds",
        delivered(child, IPI),
    );
}

/// AssertInterrupt and AssertVirtualInterrupt (0303h) of a fixed interrupt to VP 1, which halts.
fn asserts(h: &mut Harness, child: u64) {
    h.check(
        "AssertInterrupt's fixed interrupt reaches a halted VP's vLAPIC, and the VP's next \
         dispatch delivers it",
        assert_interrupt(child, ASSERTED) == Status::SUCCESS && delivered(child, ASSERTED),
    );
    let (asserted, wake) = assert_virtual(child, VIRTUAL);
    h.check(
        "AssertVirtualInterrupt (0303h) of a fixed interrupt names the halted VP that its \
         destination names in its wake set",
        asserted == Status::SUCCESS && wake == only(1),
    );
    h.check(
        "that VP's next dispatch delivers the interrupt",
        delivered(child, VIRTUAL),
    );
}

/// AssertInterrupt of a fixed interrupt on `vector` to VP 1: the call's status.
fn assert_interrupt(child: u64, vector: u8) -> Status {
    // The VP, the type (fixed), and the vector.
    let input = [child, 1, u64::from(vector)];
    // SAFETY: AssertInterrupt writes none of the root's memory.
    status(unsafe { hypercall::paged(Control::simple(CallCode::ASSERT_INTERRUPT), input) })
}

/// AssertVirtualInterrupt (0303h) of a fixed interrupt on `vector` to the APIC ID 1, VP 1's: the
/// call's status, and the wake set in its output.
fn assert_virtual(child: u64, vector: u8) -> (Status, WakeSet) {
    // The control (fixed, edge-triggered, physical), the destination, and the vector, with VTL 0.
    let input = [child, 0, 1, u64::from(vector)];
    let control = Control::simple(CallCode::ASSERT_VIRTUAL_INTERRUPT);
    // SAFETY: AssertVirtualInterrupt writes only the output page.
    let asserted = status(unsafe { hypercall::paged(control, input) });
    let mut wake = WakeSet::default();
    for (k, bytes) in wake.0.chunks_mut(8).enumerate() {
        bytes.copy_from_slice(&hypercall::output(k).to_le_bytes());
    }
    (asserted, wake)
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

/// Has VP 1, active, run from `entry`, an offset in its code segment, a copy of its code, at its
/// next dispatch: SetVpRegisters' status.
fn resume(child: u64, entry: usize) -> Status {
    let registers = [
        (RegisterName::INTERNAL_ACTIVITY_STATE, 0, 0),
        (RegisterName::RIP, entry as u64, 0),
    ];
    set_vp_registers(child, 1, &registers)
}

/// Whether VP 1's dispatch, which ended with `outcome`, started it in real mode at guest page
/// `page`, a copy of its code: its first exit, which this completes, writes the CS that it has there.
fn started(outcome: Result<DispatchOutcome, Status>, page: usize) -> bool {
    let segment = (page << 8) as u64;
    let at = RUN[1].io().map(|io| {
        let cs = io.header.cs;
        (cs.selector, cs.base, io.header.rip, io.rax & 0xffff)
    });
    outcome == Ok(DispatchOutcome::EXIT)
        && at == Some((segment as u16, segment << 4, 2, segment))
        && RUN[1].complete(PORT, 2).is_some()
}

/// Whether VP 0's next dispatch, which sends VP 1 an IPI, ends INTERRUPTED with VP 1 alone in its
/// wake set.
fn woke(child: u64) -> bool {
    dispatch(child, 0) == Ok(DispatchOutcome::INTERRUPTED) && RUN[0].control().wake == only(1)
}

/// Whether VP 1's next dispatch enters it with `vector`, whose handler writes it to the port, and
/// the one after that, once the handler returned, finds it halted again.
fn delivered(child: u64, vector: u8) -> bool {
    dispatch(child, 1) == Ok(DispatchOutcome::EXIT)
        && RUN[1]
            .complete(PORT, 2)
            .is_some_and(|al| al as u8 == vector)
        && dispatch(child, 1) == Ok(DispatchOutcome::HALTED)
}

/// Whether VP 1's timer fired at `outcome`, its dispatch's, or, should the deadline have passed
/// between hv's decision that the VP halts and the dispatch's return, which then reads it as 1, at
/// the next dispatch's. The timer's handler writes its vector at an exit, which this completes.
fn fired(child: u64, outcome: Result<DispatchOutcome, Status>) -> bool {
    let passed = outcome == Ok(DispatchOutcome::HALTED) && RUN[1].control().deadline == 1;
    let outcome = if passed { dispatch(child, 1) } else { outcome };
    outcome == Ok(DispatchOutcome::EXIT)
        && RUN[1].complete(PORT, 2).is_some_and(|al| al as u8 == TIMER)
}

/// The wake set that names VP `vp` alone.
fn only(vp: usize) -> WakeSet {
    let mut wake = WakeSet::default();
    wake.0[vp / 8] = 1 << (vp % 8);
    wake
}

/// GetVpState or SetVpState of VP 1's `APIC` state, in [`STATE`]: whether it succeeded, with the
/// state's size.
fn state(child: u64, code: CallCode) -> bool {
    let input = [
        child,
        1 | u64::from(StateType::APIC.0) << 32,
        1,
        SHARED.frame(STATE),
    ];
    // SAFETY: the calls write only the output page and the state's page, which the case reads
    // once they return.
    let called = status(unsafe { hypercall::paged(Control::simple(code), input) });
    called == Status::SUCCESS
        && (code != CallCode::GET_VP_STATE || hypercall::output(0) == APIC_STATE)
}

/// The `APIC` state in [`STATE`].
fn read_state() -> [u32; APIC_STATE as usize / 4] {
    // SAFETY: the page is the case's, and no call writes it now.
    core::array::from_fn(|k| unsafe { SHARED.page(STATE).cast::<u32>().add(k).read_volatile() })
}

/// Writes `state` to [`STATE`], for SetVpState.
fn write_state(state: &[u32; APIC_STATE as usize / 4]) {
    for (k, &word) in state.iter().enumerate() {
        // SAFETY: the page is the case's, and no call reads it now.
        unsafe { SHARED.page(STATE).cast::<u32>().add(k).write_volatile(word) };
    }
}

/// The data page's doubleword at byte `at`, a count that a VP may be raising on an AP now.
fn live(at: usize) -> u32 {
    // SAFETY: the page is the case's. A VP may write the count now, but the doubleword is aligned,
    // so a volatile read gives it as it was before or after a write, and the case looks only for a
    // change.
    unsafe { SHARED.page(DATA).add(at).cast::<u32>().read_volatile() }
}

/// The TSC's frequency, in Hz, which hv's discovery reports.
fn tsc_frequency() -> u64 {
    let frequency = x86::cpuid(LEAF_TSC_FREQUENCY, 0);
    u64::from(frequency.eax) | u64::from(frequency.ebx) << 32
}

/// The data page's slot at byte `at`.
fn slot(at: usize) -> u64 {
    // SAFETY: the page is the case's, and no VP runs now.
    unsafe { SHARED.page(DATA).add(at).cast::<u64>().read_volatile() }
}
