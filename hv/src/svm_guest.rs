// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SVM guest test, the test hook of the `svm-guest` scenario (docs/architecture/svm-backend.md,
//! "Scenarios and CI", stage 2): every CPU with SVM enabled runs a trivial real-mode guest through
//! hv-intrinsics' VMRUN trampoline as it comes online, the bootstrap processor before it starts
//! the APs. Each CPU first stores its own state in its host VMCB, which the trampoline loads back
//! after each exit. Then its guest is gated once, kicked once, which makes it exit with an NMI
//! before its first instruction, and run to its CPUID and, past it, to its VMMCALL, with every
//! mitigation that the CPU supports. Where the CPU takes a guest value of IA32_SPEC_CTRL other than
//! hv's, the guest then reads the value that its entry loaded, writes another, which its exit
//! saves while hv gets its own back, and reads that one after the next entry. Under WHPX, whose
//! CPUID doesn't list the MSR, the MSR takes values but doesn't keep them, so a round of those
//! runs that lost a value to 0 goes again, and the CPU reports the losses as WHPX's limit rather
//! than fails. Last, the guest runs to its VMMCALL once more, with IA32_DEBUGCTL's BTF switched,
//! which the exit reads back. Its VMCB sets the intercepts that every VMCB of hv's does (hv-svm's
//! `Vectors`), and runs it on nested page tables that map only its code page, at a low
//! guest-physical address. The CPUs share the code page, the nested tables, and permission maps
//! that intercept every port and every MSR but IA32_SPEC_CTRL, all in hv's image, which the
//! bootstrap processor builds before any CPU runs the guest. Each CPU records how its runs went,
//! and the bootstrap processor logs it once the APs are online, so that an AP's start doesn't wait
//! for the console.

use core::sync::atomic::{AtomicU32, Ordering};

use hv_intrinsics::cpu;
use hv_intrinsics::msr;
use hv_intrinsics::svm::{Entry, Gprs, Kick, Switch};
use hv_svm::filter::Maps;
use hv_svm::intercepts::Vectors;
use hv_svm::offer::MACHINE_CHECK;
use hv_svm::vmcb::{Segment, Vmcb};
use hv_virt::caps::Intercepts;
use hv_virt::filter::FilterPolicy;
use vstd::prelude::{Ghost, Tracked};

use crate::gdt;
use crate::log::{error, info};
use crate::mitigation;
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::vmx::physical;

/// A 4-KByte page of the shared guest setup.
#[repr(C, align(4096))]
struct Page([u64; 512]);

/// The pages that the CPUs share, in this order.
const NPT_PML4: usize = 0;
const NPT_PDPT: usize = 1;
const NPT_PD: usize = 2;
const NPT_PT: usize = 3;
const CODE: usize = 4;

static mut PAGES: [Page; 5] = [const { Page([0; 512]) }; 5];

/// The permission maps that the CPUs share.
static mut MAPS: Maps = Maps {
    io: [0; 1536],
    msr: [0; 1024],
};

/// The CPUs' guest VMCBs, by CPU index.
// SAFETY: a VMCB is integers, for which zero is a value.
static mut VMCBS: [Vmcb; MAX_CPUS] = unsafe { core::mem::zeroed() };

/// The guest's code, at the start of its page, in real mode: ADD EBX, ECX, CPUID, VMMCALL, then a
/// loop.
const GUEST_CODE: [u8; 10] = [0x66, 0x01, 0xcb, 0x0f, 0xa2, 0x0f, 0x01, 0xd9, 0xeb, 0xfe];
const CPUID_RIP: u64 = 3;
const VMMCALL_RIP: u64 = 5;

/// The guest's IA32_SPEC_CTRL code, at `SPEC_RIP` in its page: RDMSR, VMMCALL, WRMSR, VMMCALL,
/// RDMSR, VMMCALL, then a loop.
const SPEC_CODE: [u8; 17] = [
    0x0f, 0x32, 0x0f, 0x01, 0xd9, 0x0f, 0x30, 0x0f, 0x01, 0xd9, 0x0f, 0x32, 0x0f, 0x01, 0xd9, 0xeb,
    0xfe,
];
const SPEC_RIP: u64 = 0x10;

/// The length of VMMCALL.
const VMMCALL_LEN: u64 = 3;

/// The guest-physical address of the guest's code page, which is its CS base.
const CODE_GPA: u64 = 0x1000;

/// Every nested entry: P, R/W, U/S, since every nested access is a user access, and A and bit 6,
/// as in hv-paging's NPT, so that no walk writes the tables, which `Hardware::lease` takes as a
/// premise (`npt_preset`): bit 6 is the leaf's dirty flag, which the processor ignores in an entry
/// that references a table (APM Vol. 2 §5.4.1).
const ENTRY: u64 = 0x67;

/// The exit codes that the guest causes (APM Vol. 2 Appendix C).
const EXIT_NMI: u64 = 0x61;
const EXIT_CPUID: u64 = 0x72;
const EXIT_VMMCALL: u64 = 0x81;

/// The registers that the guest adds, and that RDMSR and WRMSR read, by number.
const RCX: usize = 1;
const RDX: usize = 2;
const RBX: usize = 3;

/// The MSRs that the mitigations use, and IA32_DEBUGCTL, which the trampoline switches.
const IA32_SPEC_CTRL: u32 = 0x48;
const IA32_PRED_CMD: u32 = 0x49;
const IA32_DEBUGCTL: u32 = 0x1d9;

/// IA32_DEBUGCTL.BTF, the only bit of a guest's value (hv-svm's `DEBUGCTL_BTF`), which acts only
/// with RFLAGS.TF, which the guest never sets.
const BTF: u64 = 0x2;

/// The physical address of shared page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// A filter policy under which every port exits, and every MSR access but IA32_SPEC_CTRL's, which
/// the guest reads and writes natively.
struct Exits;

impl FilterPolicy for Exits {
    fn msr_exits(&self, msr: u32, _write: bool) -> bool {
        msr != IA32_SPEC_CTRL
    }

    fn port_exits(&self, _port: u16) -> bool {
        true
    }
}

/// Builds the guest's code page, its nested tables, a 4-level walk of `ENTRY`s that maps
/// guest-physical `CODE_GPA` to the code page, writable and executable, and the permission maps.
/// The bootstrap processor calls this once, after `vmx::locate` and before any CPU runs the guest.
pub fn build() {
    let entries = [
        (NPT_PML4, (CODE_GPA >> 39) & 0x1ff, page(NPT_PDPT) | ENTRY),
        (NPT_PDPT, (CODE_GPA >> 30) & 0x1ff, page(NPT_PD) | ENTRY),
        (NPT_PD, (CODE_GPA >> 21) & 0x1ff, page(NPT_PT) | ENTRY),
        (NPT_PT, (CODE_GPA >> 12) & 0x1ff, page(CODE) | ENTRY),
    ];
    let pages = &raw mut PAGES;
    for (table, index, entry) in entries {
        // SAFETY: only the bootstrap processor writes the pages, before any CPU runs the guest.
        unsafe { (*pages)[table].0[index as usize] = entry };
    }
    // SAFETY: as above; the code page is the shared page `CODE`.
    let code = unsafe { &mut (*pages)[CODE].0 };
    let spec = SPEC_CODE
        .iter()
        .enumerate()
        .map(|(i, b)| (SPEC_RIP as usize + i, b));
    for (i, byte) in GUEST_CODE.iter().enumerate().chain(spec) {
        code[i / 8] |= u64::from(*byte) << (8 * (i % 8));
    }
    let maps = &raw mut MAPS;
    // SAFETY: as for the pages.
    unsafe { (*maps).fill(&Exits) };
}

/// A real-mode segment with base `base` and attributes `attributes`.
fn real(selector: u16, attributes: u16, base: u64) -> Segment {
    Segment {
        selector,
        attributes,
        limit: 0xffff,
        base,
    }
}

/// Whether this CPU has INVLPGB (CPUID Fn8000_0008_EBX[3]), whose intercept a VMCB sets only there.
fn invlpgb() -> bool {
    cpu::cpuid(0x8000_0000, 0).eax >= 0x8000_0008 && cpu::cpuid(0x8000_0008, 0).ebx & (1 << 3) != 0
}

/// Prepares `vmcb` for the guest: the intercepts that every VMCB of hv's sets, with physical
/// interrupts, NMIs, and machine checks, the shared maps and nested tables, ASID 1, and the guest
/// at the start of its code, in real mode, with EFER.SVME set, as VMRUN requires.
fn prepare(vmcb: &mut Vmcb) {
    let intercepts = Intercepts {
        external_interrupt: true,
        nmi: true,
        hlt: false,
        mwait: false,
        monitor: false,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: MACHINE_CHECK,
    };
    let v = Vectors::of(intercepts, invlpgb());
    let maps = physical(&raw const MAPS as u64);
    let c = &mut vmcb.control;
    (c.intercept_cr, c.intercept_dr, c.intercept_exceptions) = (v.cr, v.dr, v.exceptions);
    (c.intercept_misc1, c.intercept_misc2, c.intercept_misc3) = (v.misc1, v.misc2, v.misc3);
    (c.iopm_base_pa, c.msrpm_base_pa) = (maps, maps + 0x3000);
    (c.guest_asid, c.tlb_control) = (1, 1);
    // V_INTR_MASKING: hv's RFLAGS.IF governs physical interrupts while the guest runs.
    c.virtual_interrupt = 1 << 24;
    // NP_ENABLE.
    c.nested_control = 1;
    c.nested_cr3 = page(NPT_PML4);
    let s = &mut vmcb.save;
    s.cs = real((CODE_GPA >> 4) as u16, 0x9b, CODE_GPA);
    (s.es, s.ss, s.ds, s.fs, s.gs) = (
        real(0, 0x93, 0),
        real(0, 0x93, 0),
        real(0, 0x93, 0),
        real(0, 0x93, 0),
        real(0, 0x93, 0),
    );
    (s.gdtr, s.idtr) = (real(0, 0, 0), real(0, 0, 0));
    (s.ldtr, s.tr) = (real(0, 0x82, 0), real(0, 0x8b, 0));
    (s.cr0, s.cr3, s.cr4, s.efer) = (0x10, 0, 0, 0x1000);
    (s.rflags, s.rip, s.rsp, s.rax) = (0x2, 0, 0, 0);
    (s.dr6, s.dr7) = (0xffff_0ff0, 0x400);
    s.g_pat = 0x0007_0406_0007_0406;
}

/// Every mitigation that this CPU supports, on: IA32_SPEC_CTRL where it has it, with the guest's
/// value hv's but for IBRS (bit 0) where the CPU takes that bit flipped, so that the entry writes
/// the guest's value and the exit reads it back; IBPB where it has IA32_PRED_CMD; and VERW, the
/// RSB fill, and the divider's clear everywhere. IA32_DEBUGCTL isn't switched: the guest runs with
/// hv's, but for its last run (`run`).
fn mitigations() -> Switch {
    // SAFETY: hv runs on its IDT, whose #GP handler resumes at the fixups, and reading
    // IA32_SPEC_CTRL changes nothing.
    let host = unsafe { msr::try_read(IA32_SPEC_CTRL) };
    let mut guest = host.unwrap_or(0);
    if let Some(value) = host {
        // SAFETY: as above; IBRS only restricts speculation, and hv's value goes back below.
        let written = unsafe { msr::try_write(IA32_SPEC_CTRL, value ^ 1) };
        // SAFETY: as above.
        let read = unsafe { msr::try_read(IA32_SPEC_CTRL) };
        // SAFETY: as above, with the value that the CPU held.
        let _ = unsafe { msr::try_write(IA32_SPEC_CTRL, value) };
        // Only a value that the MSR holds, as it reads back, can show a switch.
        if written && read == Some(value ^ 1) {
            guest = value ^ 1;
        }
    }
    // SAFETY: as above, and an IBPB only flushes predictions.
    let ibpb = unsafe { msr::try_write(IA32_PRED_CMD, 1) };
    Switch {
        guest_spec_ctrl: guest,
        host_spec_ctrl: host.unwrap_or(0),
        guest_debugctl: 0,
        verw_selector: gdt::DATA_SELECTOR,
        spec_ctrl: host.is_some(),
        debugctl: false,
        clear_divider: true,
        verw: true,
        fill_rsb: true,
        ibpb,
    }
}

/// Another value of IA32_SPEC_CTRL than `first` that the CPU takes, for the guest to write: hv's,
/// `host`, with STIBP (bit 1) or SSBD (bit 2) flipped where the MSR holds that, or hv's itself.
fn second_spec_ctrl(host: u64, first: u64) -> u64 {
    for control in [2, 4] {
        let value = host ^ control;
        if value == first {
            continue;
        }
        // SAFETY: as in `mitigations`; STIBP and SSBD only restrict speculation, and hv's value
        // goes back below.
        let written = unsafe { msr::try_write(IA32_SPEC_CTRL, value) };
        // SAFETY: as above.
        let read = unsafe { msr::try_read(IA32_SPEC_CTRL) };
        // SAFETY: as above, with the value that the CPU held.
        let _ = unsafe { msr::try_write(IA32_SPEC_CTRL, host) };
        if written && read == Some(value) {
            return value;
        }
    }
    host
}

/// What the guest saw of its IA32_SPEC_CTRL (`run`): the value that its first entry loaded, the
/// one that it wrote, `second`, as its exit saved it, and the one that its next entry loaded; and
/// whether each of its three runs exited for its VMMCALL with hv's value back.
#[derive(Clone, Copy)]
struct Spec {
    second: u64,
    loaded: u64,
    saved: u64,
    reloaded: u64,
    exits: bool,
}

impl Spec {
    /// The guest saw every value that its runs gave it: `chosen` first, then its own, and hv got
    /// its own back after each run.
    fn seen(&self, chosen: u64) -> bool {
        self.exits
            && self.loaded == chosen
            && self.saved == self.second
            && self.reloaded == self.second
    }

    /// The guest's runs went as `seen` says but for values that read 0, which WHPX's MSR goes back
    /// to: each run exited for its VMMCALL with hv's value back, and each value that the guest or
    /// its exit read is the one that `seen` wants, or 0.
    fn zeroed(&self, chosen: u64) -> bool {
        let read = [
            (self.loaded, chosen),
            (self.saved, self.second),
            (self.reloaded, self.second),
        ];
        let kept_or_zero = |&(value, wanted): &(u64, u64)| value == wanted || value == 0;
        self.exits && read.iter().all(kept_or_zero)
    }
}

/// CPUID 4000_0000H's signature under Hyper-V, which WHPX runs on, "Microsoft Hv", in EBX, ECX,
/// and EDX.
const HYPER_V_SIGNATURE: [u32; 3] = [0x7263_694d, 0x666f_736f, 0x7648_2074];

/// How many rounds of the guest's IA32_SPEC_CTRL runs a CPU makes, at most, where the MSR doesn't
/// keep its values (`loses_spec_ctrl`). A round takes about 150 µs under WHPX, which loses values
/// in bursts on a loaded host, so the rounds span about 10 ms.
const SPEC_ROUNDS: u32 = 64;

/// Whether CPU `index`'s IA32_SPEC_CTRL may lose a value that nothing overwrote: a hypervisor with
/// Hyper-V's CPUID signature runs hv (CPUID.01H:ECX[31], and the signature at 4000_0000H), as WHPX
/// does, and CPUID doesn't list the MSR (hv-vp's verified `Enumerated::has_spec_ctrl`), so hv's
/// mitigations leave it alone. WHPX's MSR takes writes and reads them back, but its value goes back
/// to 0 hundreds of times a second, whether hv runs a guest or not
/// (docs/architecture/svm-backend.md, "Scenarios and CI").
fn loses_spec_ctrl(index: usize) -> bool {
    let leaf = cpu::cpuid(0x4000_0000, 0);
    cpu::cpuid(1, 0).ecx & (1 << 31) != 0
        && [leaf.ebx, leaf.ecx, leaf.edx] == HYPER_V_SIGNATURE
        && !mitigation::enumerated(index).has_spec_ctrl()
}

/// How the guest's runs went on a CPU, which the CPU records before it comes online (`run`), and
/// the bootstrap processor logs once the APs are online (`report`).
#[derive(Clone, Copy)]
struct Outcome {
    entries: [Entry; 4],
    nmi: (u64, u64),
    cpuid: (u64, u64),
    vmmcall: (u64, u64),
    sum: bool,
    spec_ctrl: bool,
    /// The CPU switched IA32_SPEC_CTRL itself, through the VMCB (GuestSpecCtrl); the guest's value
    /// that the hook chose; what the guest saw of it, where the CPU took a value other than hv's,
    /// in its last round of runs; and the MSR after the runs.
    hardware: bool,
    chosen: u64,
    spec: Option<Spec>,
    after: Option<u64>,
    /// The rounds before the last that lost a value, where the MSR doesn't keep its values
    /// (`loses_spec_ctrl`), and what the guest saw in the first of them.
    lost_rounds: u32,
    first_lost: Option<Spec>,
    /// The last run, with IA32_DEBUGCTL's BTF switched, exited at the guest's VMMCALL, its exit
    /// read back no bit but BTF, and hv's 0 was back after it; what the exit read back; and the
    /// MSR after the run.
    debugctl: bool,
    debugctl_read: u64,
    debugctl_after: Option<u64>,
    kick_taken: bool,
    switch: Switch,
    ticks: u64,
}

impl Outcome {
    /// The runs went as the guest's code says.
    fn ok(&self) -> bool {
        self.entries == [Entry::Gated, Entry::Exited, Entry::Exited, Entry::Exited]
            && self.nmi == (EXIT_NMI, 0)
            && self.cpuid == (EXIT_CPUID, CPUID_RIP)
            && self.vmmcall == (EXIT_VMMCALL, VMMCALL_RIP)
            && self.sum
            && self.spec_ctrl
            && self.debugctl
            && self.kick_taken
    }
}

/// Each CPU's outcome, by CPU index, which only that CPU writes, once, before it comes online.
static mut OUTCOMES: [Option<Outcome>; MAX_CPUS] = [None; MAX_CPUS];

/// Runs the guest on this CPU, whose data is `cpu`, if it has SVM enabled, and records how it
/// went, for `report`.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, which calls it once, after `svm::start` and
/// `mitigation::settle`, which establishes what the trampoline's barriers need, before it comes
/// online, and after the bootstrap processor's `build`.
pub unsafe fn run(cpu: &PerCpu) {
    // SAFETY: this is the CPU's own data, and it isn't online yet, so no other CPU reads its SVM
    // state, and this is the only reference to it.
    let Some(svm) = (unsafe { cpu.svm_mut() }) else {
        return;
    };
    let start = cpu::read_tsc();
    let i = cpu.index as usize;
    // SAFETY: only the address is taken.
    let guest = unsafe { &raw mut VMCBS[i] };
    let guest_pa = physical(guest as u64);
    // SAFETY: this CPU runs it, with SVM on (`svm::start`).
    unsafe { svm.save_host() };
    // Trusted premise (`Handle::claim`): the ghost address is `guest_pa`, this CPU's guest VMCB, a
    // page of hv's image that never holds a frame of hv's guests' tables.
    let _claim = percpu::handle().claim(Ghost::assume_new());
    // SAFETY: the guest VMCB is this CPU's own, which the processor reads and writes only while
    // `Cpu::vmrun_guest` runs.
    let vmcb = || unsafe { &mut *guest };
    prepare(vmcb());
    let mut gprs = Gprs { regs: [0; 16] };
    (gprs.regs[RCX], gprs.regs[RBX]) = (0x1234_5678, 0x0101_0101);
    let mut switch = mitigations();
    let chosen = switch.guest_spec_ctrl;
    // A CPU with GuestSpecCtrl (CPUID Fn8000_000A_EDX[20]) loads the guest's IA32_SPEC_CTRL from
    // the VMCB at VMRUN and saves it there at #VMEXIT, while its writes outside a guest reach only
    // hv's copy. There the guest's value goes into the VMCB, and the trampoline gets hv's value for
    // both sides, as `hv_svm::cpu::Cpu::switch` does: it skips the entry's write, and still writes
    // hv's value after every exit, which re-arms IBRS.
    let hardware = switch.spec_ctrl && cpu::cpuid(0x8000_000a, 0).edx & (1 << 20) != 0;
    if hardware {
        switch.guest_spec_ctrl = switch.host_spec_ctrl;
        vmcb().save.spec_ctrl = chosen;
    }
    let (closed, open) = (AtomicU32::new(1), AtomicU32::new(0));
    let kick = Kick {
        flag: &cpu.kick,
        apic_id: cpu.apic_id,
    };
    // SAFETY: SVM is on with this CPU's host save area, and hv runs with RFLAGS.IF clear; the
    // guest's VMCB keeps it to its code page, intercepts physical interrupts and NMIs, and no SMIs,
    // and is this CPU's own; the host VMCB holds hv's state from `save_host`; `mitigations` found
    // what `switch` turns on; IA32_DEBUGCTL holds 0, since `svm::start` cleared it
    // (`hv_svm::cpu::enable`) and only the trampoline writes it afterwards, putting 0 back, and the
    // maps make the guest's writes to it exit, as they make every MSR access but IA32_SPEC_CTRL's;
    // and the kick is this CPU's, in x2APIC mode. Trusted premises (`Cpu::vmrun_guest`): the claim
    // is the one above, on `guest_pa`; the controls are the guest VMCB's, as `prepare` set them,
    // with nested paging, ASID 1, and TLB control 01h, so that each VMRUN flushes what the CPU
    // caches under every ASID and commits it to none; and hv keeps the nested tables that they
    // name, the test's own in hv's image, which map only the guest's code page, with entries that
    // preset their accessed and dirty flags (`ENTRY`), as a guest's, but no child's, so `child` is
    // false. The controls intercept physical interrupts, NMIs, and MSR accesses through the MSRPM
    // (`Vectors::of`), and `icr` is word 41h of the maps' MSRPM, which nothing writes after
    // `build`, and whose bit 33 makes the guest's writes of the x2APIC ICR exit, as `Exits` has
    // them do. hv labels the guest's code page as a page that it doesn't keep for itself, so that
    // the guest may reach it (`Labels::allowed`), and the MSRPM's frames as frames of its guests'
    // filters.
    let mut enter = |gate: Option<&AtomicU32>, kick: Option<&Kick>| unsafe {
        svm.vmrun_guest(
            &mut gprs,
            guest_pa,
            gate,
            &mut switch,
            kick,
            Tracked::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        )
    };
    let gated = enter(Some(&closed), None);
    let kicked = enter(Some(&open), Some(&kick));
    let nmi = (vmcb().control.exit_code, vmcb().save.rip);
    let first = enter(None, None);
    let cpuid = (vmcb().control.exit_code, vmcb().save.rip);
    vmcb().save.rip = VMMCALL_RIP;
    let second = enter(None, None);
    let vmmcall = (vmcb().control.exit_code, vmcb().save.rip);
    let sum = gprs.regs[RBX] as u32 == 0x1335_5779 && gprs.regs[RCX] == 0x1234_5678;
    let host_spec_ctrl = switch.host_spec_ctrl;
    // One run of the guest's IA32_SPEC_CTRL code to its next VMMCALL, past which it moves the
    // guest: whether it exited there with hv's value back.
    let mut spec_entry = |gprs: &mut Gprs, switch: &mut Switch| {
        // SAFETY: as for `enter`'s entries, with their premises; the guest's code also reads and
        // writes IA32_SPEC_CTRL, with values that the CPU takes.
        let e = unsafe {
            svm.vmrun_guest(
                gprs,
                guest_pa,
                None,
                switch,
                None,
                Tracked::assume_new(),
                Ghost::assume_new(),
                Ghost::assume_new(),
                Ghost::assume_new(),
            )
        };
        // SAFETY: as in `mitigations`.
        let now = unsafe { msr::try_read(IA32_SPEC_CTRL) };
        let exited = e == Entry::Exited && vmcb().control.exit_code == EXIT_VMMCALL;
        vmcb().save.rip += VMMCALL_LEN;
        exited && now == Some(host_spec_ctrl)
    };
    // Rounds of the guest's IA32_SPEC_CTRL runs, each from the start of its code with the value
    // that the hook chose: one, or, where the MSR doesn't keep its values (`loses_spec_ctrl`), up
    // to `SPEC_ROUNDS`, until one sees them all, while each that doesn't went wrong only by values
    // that read 0 (`Spec::zeroed`).
    let lossy = loses_spec_ctrl(i);
    let (mut lost_rounds, mut first_lost) = (0, None);
    let spec = (switch.spec_ctrl && chosen != host_spec_ctrl).then(|| {
        let second = second_spec_ctrl(host_spec_ctrl, chosen);
        loop {
            vmcb().save.rip = SPEC_RIP;
            // RDMSR and WRMSR take the MSR in ECX and the value in EDX:EAX, and the VMCB holds RAX.
            (gprs.regs[RCX], gprs.regs[RDX]) = (u64::from(IA32_SPEC_CTRL), 0);
            let read = spec_entry(&mut gprs, &mut switch);
            let loaded = vmcb().save.rax & 0xffff_ffff;
            (vmcb().save.rax, gprs.regs[RDX]) = (second, 0);
            let written = spec_entry(&mut gprs, &mut switch);
            let saved = if hardware {
                vmcb().save.spec_ctrl
            } else {
                switch.guest_spec_ctrl
            };
            let reread = spec_entry(&mut gprs, &mut switch);
            let reloaded = vmcb().save.rax & 0xffff_ffff;
            let s = Spec {
                second,
                loaded,
                saved,
                reloaded,
                exits: read && written && reread,
            };
            if s.seen(chosen) || !lossy || !s.zeroed(chosen) || lost_rounds + 1 == SPEC_ROUNDS {
                break s;
            }
            lost_rounds += 1;
            first_lost = first_lost.or(Some(s));
            if hardware {
                vmcb().save.spec_ctrl = chosen;
            } else {
                switch.guest_spec_ctrl = chosen;
            }
        }
    });
    // SAFETY: as in `mitigations`.
    let after = unsafe { msr::try_read(IA32_SPEC_CTRL) };
    let seen = spec.is_none_or(|s| s.seen(chosen));
    let spec_ctrl = !switch.spec_ctrl || (seen && after == Some(host_spec_ctrl));
    // The last run, to the guest's VMMCALL with IA32_DEBUGCTL's BTF switched, whose exit reads the
    // MSR back: BTF where the CPU keeps it, since the guest takes no #DB. It comes after the
    // IA32_SPEC_CTRL runs, so that those run as without it.
    (switch.guest_debugctl, switch.debugctl) = (BTF, true);
    vmcb().save.rip = VMMCALL_RIP;
    // SAFETY: as for `enter`'s entries, with their premises; IA32_DEBUGCTL takes BTF, an
    // architectural bit (APM Vol. 2 §13.1.1.6), and only the trampoline writes it, putting hv's 0
    // back.
    let last = unsafe {
        svm.vmrun_guest(
            &mut gprs,
            guest_pa,
            None,
            &mut switch,
            None,
            Tracked::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        )
    };
    // SAFETY: as in `mitigations`; reading IA32_DEBUGCTL changes nothing.
    let debugctl_after = unsafe { msr::try_read(IA32_DEBUGCTL) };
    let debugctl = last == Entry::Exited
        && vmcb().control.exit_code == EXIT_VMMCALL
        && switch.guest_debugctl & !BTF == 0
        && debugctl_after == Some(0);
    let outcome = Outcome {
        entries: [gated, kicked, first, second],
        nmi,
        cpuid,
        vmmcall,
        sum,
        spec_ctrl,
        hardware,
        chosen,
        spec,
        after,
        lost_rounds,
        first_lost,
        debugctl,
        debugctl_read: switch.guest_debugctl,
        debugctl_after,
        kick_taken: !cpu.kick.load(Ordering::Acquire),
        switch,
        ticks: cpu::read_tsc().wrapping_sub(start),
    };
    let outcomes = &raw mut OUTCOMES;
    // SAFETY: only this CPU writes its slot, before it comes online, which publishes the write.
    unsafe { (*outcomes)[i] = Some(outcome) };
}

/// Logs how the guest's runs went on each online CPU. The bootstrap processor calls this once the
/// APs are online.
///
/// # Safety
///
/// No CPU in `cpus` that is online runs `run` any more.
pub unsafe fn report(cpus: &[PerCpu]) {
    let outcomes = &raw const OUTCOMES;
    for cpu in cpus.iter().filter(|cpu| cpu.online.load(Ordering::Acquire)) {
        // SAFETY: the CPU wrote its slot, if ever, before it came online, which the load above
        // observed, and writes it no more.
        let Some(o) = (unsafe { (*outcomes)[cpu.index as usize] }) else {
            continue;
        };
        if o.ok() {
            info!(
                "SVM: CPU {}: the guest ran through VMRUN: gated, then exits {EXIT_NMI:#x} with a \
                 self-kick, {EXIT_CPUID:#x}, and {EXIT_VMMCALL:#x}, in {} TSC ticks",
                cpu.index, o.ticks
            );
            let switched = o.chosen != o.switch.host_spec_ctrl;
            let spec_ctrl = match (o.switch.spec_ctrl, switched, o.hardware) {
                (false, _, _) => "absent",
                (true, false, _) => "kept at hv's value",
                (true, true, false) => "switched by the trampoline",
                (true, true, true) => "switched by the CPU, through the VMCB",
            };
            let btf = if o.debugctl_read & BTF != 0 {
                "kept"
            } else {
                "not kept"
            };
            info!(
                "SVM: CPU {}: mitigations: IA32_SPEC_CTRL {spec_ctrl}, IBPB {}, VERW, the RSB fill, \
                 and DIV0; IA32_DEBUGCTL switched, with BTF {btf} across the run",
                cpu.index, o.switch.ibpb
            );
            if let Some(s) = o.first_lost {
                info!(
                    "SVM: CPU {}: IA32_SPEC_CTRL: WHPX's limit: the MSR, which its CPUID doesn't \
                     list, lost values to 0 in the guest's runs, which went again until a round \
                     kept them all (lost rounds {}; the first: the guest read {:#x}, its exit \
                     saved {:#x}, it read {:#x} again)",
                    cpu.index, o.lost_rounds, s.loaded, s.saved, s.reloaded
                );
            }
        } else {
            let (second, loaded, saved, reloaded, exits) = o.spec.map_or((0, 0, 0, 0, true), |s| {
                (s.second, s.loaded, s.saved, s.reloaded, s.exits)
            });
            error!(
                "SVM: CPU {}: the guest's runs went wrong: {:?}, exits {:x?}, {:x?}, {:x?}, \
                 registers added {}, IA32_SPEC_CTRL switched {} (by the CPU {}, the guest's {:#x} \
                 then {:#x}: it read {:#x}, its exit saved {:#x}, it read {:#x} again, its exits \
                 gave hv's back {}, in its last round, after lost rounds {}; hv's {:#x}, then \
                 {:x?}), IA32_DEBUGCTL switched {} (read back {:#x}, then hv's {:x?}), kick \
                 taken {}",
                cpu.index,
                o.entries,
                o.nmi,
                o.cpuid,
                o.vmmcall,
                o.sum,
                o.spec_ctrl,
                o.hardware,
                o.chosen,
                second,
                loaded,
                saved,
                reloaded,
                exits,
                o.lost_rounds,
                o.switch.host_spec_ctrl,
                o.after,
                o.debugctl,
                o.debugctl_read,
                o.debugctl_after,
                o.kick_taken
            );
        }
    }
}
