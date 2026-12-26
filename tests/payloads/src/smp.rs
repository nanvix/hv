// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APs, which the BSP starts with INIT-SIPI-SIPI. Under hv, the root's INITs and SIPIs are
//! hv-level signals: hv intercepts the x2APIC ICR, and runs each CPU's INIT and SIPI state machine
//! (docs/PLAN.md section 4.3).
//!
//! An AP starts in real mode at the first byte of a trampoline page below 1 MiB. The trampoline
//! enters long mode on the BSP's page tables and jumps to `ap_virt64` in the image, where the AP
//! loads the payload's GDT and IDT, and enters x2APIC mode. It reports to the BSP through its
//! mailbox, runs every CPU's cases once the BSP lets it, reports their outcomes, and halts. The BSP
//! starts one AP at a time, so one page serves them all. Once an AP halts with interrupts on, the
//! BSP can have it run a function (`call`).

use core::arch::global_asm;
use core::cell::{Cell, UnsafeCell};
use core::hint;
use core::mem::{self, offset_of};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};

use crate::boot::Info;
use crate::cases;
use crate::cmdline::Env;
use crate::harness::{Harness, Summary};
use crate::{apic, idt, irq, nmi, time, x86};

/// The most APs that the payload starts.
pub const APS: usize = 31;
/// An AP's mailbox states: it has started, the BSP lets it run the cases, it has, and the BSP has
/// it halt without them.
pub const ONLINE: u32 = 1;
const GO: u32 = 2;
pub const DONE: u32 = 3;
const PARK: u32 = 4;
/// The BSP has an AP halt with interrupts on, and the AP does.
const LISTEN: u32 = 5;
const LISTENING: u32 = 6;
/// How long the BSP waits for an AP to listen before it repeats the NMI, in microseconds.
const WAKE_US: u64 = 1_000;
const STACK_SIZE: usize = 16 * 1024;
/// The ICR's INIT, asserted and de-asserted (both level-triggered), and its SIPI, whose vector is
/// the page number.
const INIT: u32 = 0xc500;
const INIT_DEASSERT: u32 = 0x8500;
const SIPI: u32 = 0x0600;
/// The waits after INIT and between the SIPIs, in microseconds (SDM Vol. 3A, section 11.4.4.1).
const INIT_US: u64 = 10_000;
const SIPI_US: u64 = 200;
/// Where the trampoline may go: conventional memory, from its second page up to the EBDA, which
/// starts at 0x9F000 at most.
const LOW_START: u64 = 0x1000;
const LOW_END: u64 = 0x9_f000;
/// The BIOS data area's EBDA segment, and its conventional memory size in KiB. Linux trusts either
/// only from 128 KiB up (reserve_bios_regions()).
const BDA_EBDA_SEGMENT: u64 = 0x40e;
const BDA_LOW_KIB: u64 = 0x413;
const BDA_MIN: u64 = 0x2_0000;
const PAGE: u64 = 0x1000;

/// How the BSP signals an AP.
#[derive(Clone, Copy)]
pub enum Sequence {
    /// The SDM's (Vol. 3A, section 11.4.4.1): INIT, 10 ms, SIPI, 200 us, and SIPI again.
    Sdm,
    /// Linux's: INIT, INIT de-assert, 10 ms, SIPI, 200 us, and SIPI again.
    Linux,
    /// INIT, then 10 ms.
    Init,
    /// INIT.
    Reset,
    /// A SIPI.
    Sipi,
}

/// What INIT left in an AP, which the trampoline records before anything changes it: EDX,
/// EFLAGS, CR0, CR3, CR4, DR6, DR7, the low halves of IA32_EFER and IA32_APIC_BASE, CS, and, in
/// x2APIC mode, the local APIC's SVR. Then, to compare EDX with, the AP's own signature,
/// CPUID.1:EAX.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct InitState {
    pub edx: u32,
    pub eflags: u32,
    pub cr0: u32,
    pub cr3: u32,
    pub cr4: u32,
    pub dr6: u32,
    pub dr7: u32,
    pub efer: u32,
    pub apic_base: u32,
    pub cs: u32,
    pub svr: u32,
    pub signature: u32,
}

/// The trampoline's parameters, at `ap_trampoline_params` in its page. The BSP writes them, and
/// the APs write `init` and count `starts`. The trampoline reaches them through their offsets.
#[repr(C)]
struct Params {
    /// LGDT's operand: the limit, then the trampoline GDT's physical address.
    gdtr: [u16; 3],
    /// Far pointers (m16:32) to the 32-bit code and to the 64-bit code.
    far32: [u16; 3],
    far64: [u16; 3],
    _padding: u16,
    /// The BSP's CR3, which the trampoline loads in 32-bit mode, so the page tables must lie below
    /// 4 GiB.
    cr3: u32,
    /// The AP's mailbox, the top of its stack, and its entry in the image.
    index: u32,
    stack: u64,
    entry: u64,
    init: InitState,
    /// How many times an AP has entered the trampoline.
    starts: u32,
}

/// The APs' mailboxes: the x2APIC ID that each AP reports, its state, how many of its checks
/// passed, failed, and were skipped, and how many NMIs it had taken when it last woke in its halt
/// loop.
static IDS: [AtomicU32; APS] = [const { AtomicU32::new(0) }; APS];
static STATES: [AtomicU32; APS] = [const { AtomicU32::new(0) }; APS];
static OUTCOMES: [[AtomicU32; 3]; APS] = [const { [const { AtomicU32::new(0) }; 3] }; APS];
static RETURNED: [AtomicU32; APS] = [const { AtomicU32::new(0) }; APS];
/// What the BSP has each AP that listens run (`call`): a function's address, until the AP takes
/// it, then [`RUNNING`] until the AP has run it, and 0 once it has, or once the BSP has withdrawn
/// or forgotten it.
static CALLS: [AtomicUsize; APS] = [const { AtomicUsize::new(0) }; APS];
/// A [`CALLS`] entry while its AP runs the function, which no function's address is.
const RUNNING: usize = usize::MAX;

/// What the APs run with, which the BSP sets before it starts any.
static HV: AtomicBool = AtomicBool::new(false);
static BOOT: AtomicPtr<Info> = AtomicPtr::new(ptr::null_mut());

#[repr(C, align(16))]
struct Stacks(UnsafeCell<[[u8; STACK_SIZE]; APS]>);

// SAFETY: only the APs touch the stacks, each its own.
unsafe impl Sync for Stacks {}

static STACKS: Stacks = Stacks(UnsafeCell::new([[0; STACK_SIZE]; APS]));

unsafe extern "C" {
    static ap_trampoline: u8;
    static ap_trampoline32: u8;
    static ap_trampoline64: u8;
    static ap_trampoline_gdt: u8;
    static ap_trampoline_params: u8;
    static ap_trampoline_end: u8;
    static ap_virt64: u8;
}

/// The offset of the trampoline's `label`.
fn offset(label: *const u8) -> u64 {
    label as u64 - &raw const ap_trampoline as u64
}

/// The end of the conventional memory that the trampoline may use: the EBDA's start, or else the
/// end of conventional memory, as the BIOS data area gives them, with Linux's bounds. Under UEFI,
/// the BIOS data area may hold anything, which the bounds catch, and the memory map still decides
/// which pages are RAM.
fn low_end() -> u64 {
    // SAFETY: the BIOS data area lies in the first page, in RAM that the boot page tables map.
    let read = |address: u64| u64::from(unsafe { ptr::read_unaligned(address as *const u16) });
    let ends = [read(BDA_EBDA_SEGMENT) << 4, read(BDA_LOW_KIB) << 10];
    let end = ends
        .into_iter()
        .filter(|&end| end >= BDA_MIN)
        .fold(LOW_END, u64::min);
    end & !(PAGE - 1)
}

/// The trampoline, in its page, and the AP that it's prepared for: its mailbox and x2APIC ID.
pub struct Trampoline {
    page: u64,
    ap: Cell<Option<(usize, u32)>>,
}

impl Trampoline {
    /// Copies the trampoline to the highest page below the EBDA that the memory map says is RAM,
    /// away from the boot information, for APs that run in `env` with `boot`. Fails if no page is
    /// free, or if the page tables lie above 4 GiB, out of the trampoline's reach: the payload's
    /// don't, since they lie in its image, which loaders put below 4 GiB (its setup header lacks
    /// XLF_CAN_BE_LOADED_ABOVE_4G).
    pub fn new(env: Env, boot: &'static Info) -> Option<Self> {
        Self::below(low_end(), env, boot)
    }

    /// Another trampoline, in a page below this one's.
    pub fn next(&self, env: Env, boot: &'static Info) -> Option<Self> {
        Self::below(self.page, env, boot)
    }

    fn below(limit: u64, env: Env, boot: &'static Info) -> Option<Self> {
        let cr3 = u32::try_from(x86::cr3()).ok()?;
        let cmdline = (boot.cmdline.as_ptr() as u64, boot.cmdline.len() as u64 + 1);
        let used = [(boot.address, boot.size), cmdline];
        let free = |page: u64| {
            let mut ram = boot.memory.regions().iter().filter(|r| r.is_ram());
            ram.any(|region| region.holds(page, PAGE))
                && used
                    .iter()
                    .all(|&(base, size)| base + size <= page || page + PAGE <= base)
        };
        let page = (LOW_START / PAGE..limit / PAGE)
            .rev()
            .map(|number| number * PAGE)
            .find(|&page| free(page))?;
        HV.store(env == Env::Hv, Ordering::Relaxed);
        BOOT.store(ptr::from_ref(boot).cast_mut(), Ordering::Relaxed);
        let len = offset(&raw const ap_trampoline_end);
        // SAFETY: the page is RAM below 1 MiB that nothing uses, which the boot page tables
        // identity-map, and the trampoline fits in it.
        unsafe {
            ptr::copy_nonoverlapping(&raw const ap_trampoline, page as *mut u8, len as usize)
        };
        let far = |label: *const u8, selector| {
            let code = page + offset(label);
            [code as u16, (code >> 16) as u16, selector]
        };
        let gdt = page + offset(&raw const ap_trampoline_gdt);
        let trampoline = Self {
            page,
            ap: Cell::new(None),
        };
        let params = trampoline.params();
        // SAFETY: the parameters lie in the page, and no AP runs the trampoline yet.
        unsafe {
            (*params).gdtr = [31, gdt as u16, (gdt >> 16) as u16];
            (*params).far32 = far(&raw const ap_trampoline32, 0x08);
            (*params).far64 = far(&raw const ap_trampoline64, 0x18);
            (*params).cr3 = cr3;
            (*params).entry = &raw const ap_virt64 as u64;
        }
        Some(trampoline)
    }

    /// The trampoline's SIPI vector.
    pub fn vector(&self) -> u32 {
        (self.page / PAGE) as u32
    }

    /// Readies the trampoline for the AP with the x2APIC ID `id`, which gets mailbox `index`. An
    /// AP always gets the same mailbox, and with it the same stack.
    pub fn prepare(&self, index: usize, id: u32) {
        let params = self.params();
        let stack = STACKS.0.get() as u64 + ((index + 1) * STACK_SIZE) as u64;
        // SAFETY: the parameters lie in the page, and no AP runs the trampoline now. `starts` is
        // aligned, and only ever accessed atomically.
        unsafe {
            (*params).index = index as u32;
            (*params).stack = stack;
            ptr::write_bytes(&raw mut (*params).init, 0, 1);
            AtomicU32::from_ptr(&raw mut (*params).starts).store(0, Ordering::Release);
        }
        STATES[index].store(0, Ordering::Release);
        self.ap.set(Some((index, id)));
    }

    /// Sends `sequence` to the AP that the trampoline is prepared for. Returns whether the APIC
    /// took the IPIs, and the PM timer timed the waits: a failure stops the sequence.
    pub fn signal(&self, sequence: Sequence) -> bool {
        // SAFETY: a SIPI starts the AP in the trampoline, which leads it to its own stack: no other
        // AP gets its mailbox.
        let send = |(_, id)| unsafe { self.send(sequence, id, 0) };
        self.ap.get().is_some_and(send)
    }

    /// As [`signal`](Self::signal), but to every CPU but this one, at once.
    ///
    /// # Safety
    ///
    /// Each SIPI in `sequence` starts all of them in the trampoline's page, which must have code that
    /// they can run at once.
    pub unsafe fn signal_others(&self, sequence: Sequence) -> bool {
        // SAFETY: the caller's contract.
        unsafe { self.send(sequence, 0, apic::OTHERS) }
    }

    /// Sends `sequence` to the CPU with the x2APIC ID `id`, or to those that `shorthand` names.
    ///
    /// # Safety
    ///
    /// Each SIPI in `sequence` starts them in the trampoline's page, which must have code for them.
    unsafe fn send(&self, sequence: Sequence, id: u32, shorthand: u32) -> bool {
        let sipi = SIPI | self.vector();
        // SAFETY: INIT stops a CPU, and the caller has code for a SIPI to start it in.
        let send = |command| unsafe { apic::send(id, command | shorthand) }.is_ok();
        let wait = |us| time::delay(us).is_ok();
        match sequence {
            Sequence::Sdm => {
                send(INIT) && wait(INIT_US) && send(sipi) && wait(SIPI_US) && send(sipi)
            }
            Sequence::Linux => {
                send(INIT)
                    && send(INIT_DEASSERT)
                    && wait(INIT_US)
                    && send(sipi)
                    && wait(SIPI_US)
                    && send(sipi)
            }
            Sequence::Init => send(INIT) && wait(INIT_US),
            Sequence::Reset => send(INIT),
            Sequence::Sipi => send(sipi),
        }
    }

    /// How many times an AP has entered the trampoline since [`prepare`](Self::prepare).
    pub fn starts(&self) -> u32 {
        // SAFETY: the parameters lie in the page. `starts` is aligned, and the APs only increment
        // it, atomically (`lock inc`), as an unexpected start may while the BSP reads it.
        unsafe { AtomicU32::from_ptr(&raw mut (*self.params()).starts) }.load(Ordering::Acquire)
    }

    /// What INIT left in the AP that last entered the trampoline.
    pub fn init_state(&self) -> InitState {
        // SAFETY: the parameters lie in the page. The AP recorded the state before it came
        // online, which the caller has seen.
        unsafe { ptr::read_volatile(&raw const (*self.params()).init) }
    }

    fn params(&self) -> *mut Params {
        (self.page + offset(&raw const ap_trampoline_params)) as *mut Params
    }
}

/// Waits for the AP with mailbox `index` to reach `state`, for `us` microseconds at most.
pub fn reached(index: usize, state: u32, us: u64) -> bool {
    time::wait_for(us, || STATES[index].load(Ordering::Acquire) >= state)
}

/// The x2APIC ID that the AP with mailbox `index` reported, once it's online.
pub fn id(index: usize) -> u32 {
    IDS[index].load(Ordering::Relaxed)
}

/// How many NMIs the AP with mailbox `index` had taken when it last woke in its halt loop. Once
/// that passes a count, the handler of the NMI that passed it has returned.
pub fn nmis_returned(index: usize) -> u32 {
    RETURNED[index].load(Ordering::Acquire)
}

/// Lets the AP with mailbox `index`, which is online, run the cases.
pub fn release(index: usize) {
    STATES[index].store(GO, Ordering::Release);
}

/// Has the AP with mailbox `index`, which is online, halt without running the cases.
pub fn park(index: usize) {
    STATES[index].store(PARK, Ordering::Release);
}

/// Has the AP with mailbox `index` and the x2APIC ID `id`, which halts with interrupts off, halt
/// with them on instead, to take interrupts, and returns whether it does within `us`
/// microseconds. An NMI wakes it for that. One that arrives after the AP checked its mailbox, but
/// before it halted, is lost, so the BSP repeats the NMI until the AP listens.
pub fn listen(index: usize, id: u32, us: u64) -> bool {
    STATES[index].store(LISTEN, Ordering::Release);
    for _ in 0..us.div_ceil(WAKE_US) {
        // SAFETY: an NMI only runs the AP's NMI handler, which returns to its halt loop.
        if unsafe { apic::send(id, apic::NMI) }.is_err() {
            return false;
        }
        if reached(index, LISTENING, WAKE_US) {
            return true;
        }
    }
    false
}

/// The mailbox and the x2APIC ID of the first AP that halts with interrupts on, if one does.
pub fn listener() -> Option<(usize, u32)> {
    listeners().next()
}

/// The mailboxes and the x2APIC IDs of the APs that halt with interrupts on.
pub fn listeners() -> impl Iterator<Item = (usize, u32)> {
    (0..APS)
        .filter(|&index| STATES[index].load(Ordering::Acquire) == LISTENING)
        .map(|index| (index, id(index)))
}

/// Has the AP with mailbox `index` and the x2APIC ID `id`, which halts with interrupts on, run
/// `f` with interrupts off, and returns whether it has. A fixed IPI on irq's vector wakes it for
/// that, but the AP may wake without it, and take the call first: under nested VMX, hv completes
/// the root's HLT at once (docs/architecture/root-partition.md). The IPI then waits, pending,
/// until `f` returns or turns interrupts on. If the AP hasn't run `f` within `us` microseconds,
/// the BSP withdraws the call, unless the AP has taken it, and then waits until `f` returns: the
/// AP never runs `f` once `call` returns.
pub fn call(index: usize, id: u32, f: fn(), us: u64) -> bool {
    match post(index, id, f) {
        Some(sent) => join(index, f, if sent { us } else { 0 }),
        None => false,
    }
}

/// The first half of [`call`], which lets the BSP go on while the AP runs `f`: it gives the AP
/// the call, and returns whether the IPI went out, or nothing if the AP doesn't listen.
pub fn post(index: usize, id: u32, f: fn()) -> Option<bool> {
    if STATES[index].load(Ordering::Acquire) != LISTENING {
        return None;
    }
    CALLS[index].store(f as usize, Ordering::Release);
    // SAFETY: the IPI only runs the AP's interrupt handler, which counts it.
    Some(unsafe { apic::send(id, irq::VECTOR as u32) }.is_ok())
}

/// Whether the AP with mailbox `index` has run the call that [`post`] gave it, within `us`
/// microseconds.
pub fn done(index: usize, us: u64) -> bool {
    time::wait_for(us, || ran(index))
}

/// The second half of [`call`], for the call `f` that [`post`] gave the AP with mailbox `index`:
/// it waits for the AP to run it for `us` microseconds, then withdraws it, unless the AP has taken
/// it, and then waits until `f` returns.
pub fn join(index: usize, f: fn(), us: u64) -> bool {
    if done(index, us) {
        return true;
    }
    if CALLS[index]
        .compare_exchange(f as usize, 0, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    {
        return false;
    }
    while !ran(index) {
        hint::spin_loop();
    }
    true
}

/// Forgets the call that the AP with mailbox `index` was running when an INIT reset it, since the
/// AP never returns from it. The BSP does so before it has the AP, once restarted, `listen` again.
pub fn forget(index: usize) {
    CALLS[index].store(0, Ordering::Release);
}

/// Whether the AP with mailbox `index` has no call: it ran the last one, or the BSP withdrew it.
fn ran(index: usize) -> bool {
    CALLS[index].load(Ordering::Acquire) == 0
}

/// The outcomes of the AP with mailbox `index`, once it's done.
pub fn outcomes(index: usize) -> Summary {
    let [passed, failed, skipped] = OUTCOMES[index]
        .each_ref()
        .map(|count| count.load(Ordering::Relaxed));
    Summary {
        passed,
        failed,
        skipped,
    }
}

/// An AP's Rust entry, on its own stack, with its trampoline's physical address.
extern "C" fn ap_start(trampoline: u64) -> ! {
    idt::load();
    let params = (trampoline + offset(&raw const ap_trampoline_params)) as *const Params;
    // SAFETY: the BSP wrote the parameters before it started the AP.
    let index = unsafe { (*params).index } as usize;
    let id = apic::init().map_or(u32::MAX, |()| apic::id());
    IDS[index].store(id, Ordering::Relaxed);
    STATES[index].store(ONLINE, Ordering::Release);
    let go = loop {
        match STATES[index].load(Ordering::Acquire) {
            GO => break true,
            // The BSP may move a parked AP on to LISTEN before the AP has seen PARK.
            PARK | LISTEN => break false,
            _ => hint::spin_loop(),
        }
    };
    if go {
        run(index, id);
    }
    while STATES[index].load(Ordering::Acquire) != LISTEN {
        x86::cli_hlt();
        // If an NMI woke the AP, its handler has returned.
        RETURNED[index].store(nmi::taken(id), Ordering::Release);
    }
    STATES[index].store(LISTENING, Ordering::Release);
    loop {
        // Interrupts stay off until the HLT, which the IPI that comes with a call wakes, even if it
        // arrives before it, and which may return without it. The AP takes the call before it runs
        // it, unless the BSP withdrew it.
        let call = CALLS[index].load(Ordering::Acquire);
        if call != 0
            && CALLS[index]
                .compare_exchange(call, RUNNING, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            // SAFETY: `call` stores only a `fn()`'s address, and the AP clears its own `RUNNING`
            // before it loads the entry again.
            let f = unsafe { mem::transmute::<usize, fn()>(call) };
            f();
            CALLS[index].store(0, Ordering::Release);
        }
        x86::sti_hlt();
        x86::cli();
    }
}

/// Runs every CPU's cases on the AP with mailbox `index` and the x2APIC ID `id`, and reports
/// their outcomes.
fn run(index: usize, id: u32) {
    let env = if HV.load(Ordering::Relaxed) {
        Env::Hv
    } else {
        Env::Native
    };
    // SAFETY: the BSP set the boot information, which is static, before it started any AP.
    let boot = unsafe { &*BOOT.load(Ordering::Relaxed) };
    let mut harness = Harness::new(env, boot, id, false);
    harness.run(cases::EVERY_CPU);
    let summary = harness.summary();
    let counts = [summary.passed, summary.failed, summary.skipped];
    for (count, value) in OUTCOMES[index].iter().zip(counts) {
        count.store(value, Ordering::Relaxed);
    }
    STATES[index].store(DONE, Ordering::Release);
}

global_asm!(
    r#"
    .section .text.trampoline, "ax"
    .code16
    .global ap_trampoline
ap_trampoline:
    /* Record what INIT left before the trampoline changes it: EDX first, then EFLAGS through a
       stack in the page, which loading SS and SP leaves alone, then the registers below. */
    mov dword ptr cs:[t_edx], edx
    mov ax, cs
    mov ss, ax
    mov sp, offset t_rm_stack
    pushfd
    pop dword ptr cs:[t_eflags]
    mov eax, cr0
    mov dword ptr cs:[t_cr0], eax
    mov eax, cr3
    mov dword ptr cs:[t_init_cr3], eax
    mov eax, cr4
    mov dword ptr cs:[t_cr4], eax
    mov eax, dr6
    mov dword ptr cs:[t_dr6], eax
    mov eax, dr7
    mov dword ptr cs:[t_dr7], eax
    mov ecx, 0xc0000080             /* IA32_EFER */
    rdmsr
    mov dword ptr cs:[t_efer], eax
    mov ecx, 0x1b                   /* IA32_APIC_BASE */
    rdmsr
    mov dword ptr cs:[t_apic_base], eax
    xor ecx, ecx
    mov cx, cs
    mov dword ptr cs:[t_cs], ecx
    test eax, 1 << 10               /* x2APIC mode, where the SVR is an MSR */
    jz 3f
    mov ecx, 0x80f                  /* the x2APIC SVR */
    rdmsr
    mov dword ptr cs:[t_svr], eax
3:
    mov eax, 1                      /* the AP's own signature, CPUID.1:EAX */
    cpuid
    mov dword ptr cs:[t_signature], eax
    lock inc dword ptr cs:[t_starts]
    /* EBX: the trampoline's physical address. */
    xor ebx, ebx
    mov bx, cs
    shl ebx, 4
    lgdt cs:[t_gdtr]
    mov eax, cr0
    and eax, ~(3 << 29)             /* CR0.CD and CR0.NW: INIT can leave the caches off */
    or eax, 1                       /* CR0.PE */
    mov cr0, eax
    jmp fword ptr cs:[t_far32]

    .code32
    .global ap_trampoline32
ap_trampoline32:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    mov eax, [ebx + t_cr3]
    mov cr3, eax
    mov eax, cr4
    or eax, 1 << 5                  /* CR4.PAE */
    mov cr4, eax
    mov ecx, 0xc0000080             /* IA32_EFER */
    rdmsr
    or eax, 1 << 8                  /* EFER.LME */
    wrmsr
    mov eax, cr0
    or eax, 1 << 31                 /* CR0.PG */
    mov cr0, eax
    jmp fword ptr [ebx + t_far64]

    .code64
    .global ap_trampoline64
ap_trampoline64:
    mov ebx, ebx
    mov rsp, [rbx + t_stack]
    mov rdi, rbx
    jmp qword ptr [rbx + t_entry]

    .balign 8
    .global ap_trampoline_gdt
ap_trampoline_gdt:
    .quad 0
    .quad 0x00cf9b000000ffff        /* 0x08: 32-bit code, accessed */
    .quad 0x00cf93000000ffff        /* 0x10: data, accessed */
    .quad 0x00af9b000000ffff        /* 0x18: 64-bit code, accessed */
    .fill 16, 1, 0                  /* the real-mode stack */
ap_trampoline_rm_stack:
    .balign 8
    .global ap_trampoline_params
ap_trampoline_params:
    .fill {params_size}, 1, 0
    .global ap_trampoline_end
ap_trampoline_end:

    .set t_rm_stack, ap_trampoline_rm_stack - ap_trampoline
    .set t_params, ap_trampoline_params - ap_trampoline
    .set t_gdtr, t_params + {gdtr}
    .set t_far32, t_params + {far32}
    .set t_far64, t_params + {far64}
    .set t_cr3, t_params + {cr3}
    .set t_stack, t_params + {stack}
    .set t_entry, t_params + {entry}
    .set t_starts, t_params + {starts}
    .set t_edx, t_params + {edx}
    .set t_eflags, t_params + {eflags}
    .set t_cr0, t_params + {cr0}
    .set t_init_cr3, t_params + {init_cr3}
    .set t_cr4, t_params + {cr4}
    .set t_dr6, t_params + {dr6}
    .set t_dr7, t_params + {dr7}
    .set t_efer, t_params + {efer}
    .set t_apic_base, t_params + {apic_base}
    .set t_cs, t_params + {cs}
    .set t_svr, t_params + {svr}
    .set t_signature, t_params + {signature}

    /* RDI: the trampoline's physical address. */
    .section .text.ap, "ax"
    .global ap_virt64
ap_virt64:
    lgdt [rip + boot_gdtr]
    lea rax, [rip + 2f]
    push 0x08
    push rax
    retfq
2:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    xor eax, eax
    mov fs, ax
    mov gs, ax
    call {ap_start}
    ud2
"#,
    params_size = const size_of::<Params>(),
    gdtr = const offset_of!(Params, gdtr),
    far32 = const offset_of!(Params, far32),
    far64 = const offset_of!(Params, far64),
    cr3 = const offset_of!(Params, cr3),
    stack = const offset_of!(Params, stack),
    entry = const offset_of!(Params, entry),
    starts = const offset_of!(Params, starts),
    edx = const offset_of!(Params, init.edx),
    eflags = const offset_of!(Params, init.eflags),
    cr0 = const offset_of!(Params, init.cr0),
    init_cr3 = const offset_of!(Params, init.cr3),
    cr4 = const offset_of!(Params, init.cr4),
    dr6 = const offset_of!(Params, init.dr6),
    dr7 = const offset_of!(Params, init.dr7),
    efer = const offset_of!(Params, init.efer),
    apic_base = const offset_of!(Params, init.apic_base),
    cs = const offset_of!(Params, init.cs),
    svr = const offset_of!(Params, init.svr),
    signature = const offset_of!(Params, init.signature),
    ap_start = sym ap_start,
);
