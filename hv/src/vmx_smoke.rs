// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX smoke test, the test hook of the `vmx-smoke` scenario: every CPU in VMX root operation
//! runs a trivial real-mode guest that exits at a CPUID (VMLAUNCH) and, resumed past it, at a
//! VMCALL (VMRESUME). It runs it twice: from a VMCS shadow of its own (`hv_vmx::run`), and then
//! through hv-virt's `ControlBlock` and `Processor`, as hv's generic code does. The CPUs share the
//! guest's code page, an EPT that maps only that page, at a low guest-physical address, and I/O and
//! MSR bitmaps that intercept nothing but writes of the x2APIC ICR, which every filter must
//! intercept, all in hv's image, and each CPU has a VMCS region of its own, with the host state
//! that the CPU took as it entered VMX operation. The bootstrap processor builds the shared pages
//! and runs the guest itself, on hv's page tables, before it starts the APs, which run the guest
//! as they start, one at a time.
//!
//! Each CPU also checks that an exit leaves hv without the guest's IA32_DEBUGCTL (`run_debugctl`),
//! and that hv switches the soft registers between the root and a child: a child's guest gets the
//! DR0 that hv set for it, and the root keeps its own (`run_soft`).

use core::sync::atomic::{AtomicBool, Ordering};

use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::msr;
use hv_intrinsics::vmx::Switch;
use hv_smp::x2apic::ICR_MSR;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::exit::Exit as VirtExit;
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, CHILD_MCE, Owned, Reg, Segment};
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::{BhbClear, Cpu, Mitigations, Region};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vmx::run::{CpuRegFile, Exit, NotRun, SoftSwitch};
use hv_vmx::vmcs::{self, Checked, Choice, Unchecked, Vmcs, VmcsRegion};
use vstd::prelude::Tracked;

use crate::log::{error, info};
use crate::nmi;
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::stop;
use crate::vmx::{self, physical};

/// A 4-KByte page of the shared guest setup.
#[repr(C, align(4096))]
struct Page([u64; 512]);

/// The pages that the CPUs share, in this order.
const EPT_PML4: usize = 0;
const EPT_PDPT: usize = 1;
const EPT_PD: usize = 2;
const EPT_PT: usize = 3;
const CODE: usize = 4;

static mut PAGES: [Page; 5] = [const { Page([0; 512]) }; 5];

/// The I/O and MSR bitmaps that the CPUs share, which intercept nothing but writes of the x2APIC
/// ICR (`Native`).
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// The CPUs' VMCS regions, by CPU index.
static mut VMCSS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// The CPUs' VMCS regions for a child's block, by CPU index.
static mut CHILD_VMCSS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// The CPUs' VMCS regions, in `VMCSS`, once they gave them to the hardware (`regions`), by CPU
/// index, for the bootstrap processor's run with the shared capabilities (`adopt`).
static mut GIVEN: [Option<VmcsRegion>; MAX_CPUS] = [const { None }; MAX_CPUS];

/// The bootstrap processor has built the shared pages.
static BUILT: AtomicBool = AtomicBool::new(false);

/// The guest's code, at the start of its page: CPUID, VMCALL, then a loop.
const GUEST_CODE: [u8; 7] = [0x0f, 0xa2, 0x0f, 0x01, 0xc1, 0xeb, 0xfe];

/// The code that reads DR0, at `SOFT_RIP` in the same page: MOV EAX, DR0, VMCALL, then a loop.
const SOFT_CODE: [u8; 8] = [0x0f, 0x21, 0xc0, 0x0f, 0x01, 0xc1, 0xeb, 0xfe];
const SOFT_RIP: u64 = 0x10;

/// The code that reads DR0 and then sets it, at `SET_RIP` in the same page: MOV EAX, DR0, MOV DR0,
/// EBX, VMCALL, then a loop.
const SET_CODE: [u8; 11] = [
    0x0f, 0x21, 0xc0, 0x0f, 0x23, 0xc3, 0x0f, 0x01, 0xc1, 0xeb, 0xfe,
];
const SET_RIP: u64 = 0x20;

/// The code that checks the IA32_SPEC_CTRL switch from the guest's side, at `SPEC_RIP` in the same
/// page, with ECX = 48h: RDMSR, VMCALL, WRMSR, VMCALL, RDMSR, VMCALL, then a loop.
const SPEC_CODE: [u8; 17] = [
    0x0f, 0x32, 0x0f, 0x01, 0xc1, 0x0f, 0x30, 0x0f, 0x01, 0xc1, 0x0f, 0x32, 0x0f, 0x01, 0xc1, 0xeb,
    0xfe,
];
const SPEC_RIP: u64 = 0x30;

/// The guest-physical address of the guest's code page, which is its real-mode CS base: VM entry
/// requires that base to fit in 32 bits, and hv's image may be anywhere.
const CODE_GPA: u64 = 0x1000;

/// The basic exit reasons that the guest causes (SDM Vol. 3D Appendix C).
const EXIT_CPUID: u32 = 10;
const EXIT_VMCALL: u32 = 18;

/// IA32_SPEC_CTRL, IA32_DEBUGCTL, and IA32_PERF_CAPABILITIES (SDM Vol. 4).
const IA32_SPEC_CTRL: u32 = 0x48;
const IA32_DEBUGCTL: u32 = 0x1d9;
const IA32_PERF_CAPABILITIES: u32 = 0x345;

/// IA32_DEBUGCTL's LBR (bit 0).
const DEBUGCTL_LBR: u64 = 1;

/// The physical address of shared page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// The physical address of the shared bitmaps: I/O bitmap A, then B, then the MSR bitmap.
fn bitmaps() -> u64 {
    physical(&raw const BITMAPS as u64)
}

/// The filter of the shared bitmaps.
fn filter() -> Filter {
    let filters = &raw const BITMAPS;
    // SAFETY: the bitmaps don't change once the bootstrap processor has built them, and they're in
    // hv's image, at `bitmaps()`. `build` filled them with `Native`, which makes the guest's writes
    // of the x2APIC ICR exit, as `Filter::new` requires, and the CPUs call this only once it has.
    unsafe { Filter::new(&*filters, bitmaps()) }
}

/// A filter policy that intercepts no port, and no MSR access but writes of the x2APIC ICR, which
/// every filter must intercept (`Filter::new`, T5).
struct Native;

impl FilterPolicy for Native {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        write && msr == ICR_MSR
    }

    fn port_exits(&self, _port: u16) -> bool {
        false
    }
}

/// Builds the guest's code page and its EPT: a 4-level walk that maps guest-physical `CODE_GPA` to
/// the code page, readable, writable, executable, and write-back. The bitmaps intercept nothing
/// but writes of the x2APIC ICR, which the guest doesn't make, so nothing that the guest does exits
/// but its CPUID and its VMCALL. The bootstrap processor calls this once, after `vmx::locate` and
/// before it starts the APs.
pub fn build() {
    let code = page(CODE);
    let entries = [
        (EPT_PML4, (CODE_GPA >> 39) & 0x1ff, page(EPT_PDPT) | 0x7),
        (EPT_PDPT, (CODE_GPA >> 30) & 0x1ff, page(EPT_PD) | 0x7),
        (EPT_PD, (CODE_GPA >> 21) & 0x1ff, page(EPT_PT) | 0x7),
        (EPT_PT, (CODE_GPA >> 12) & 0x1ff, code | 0x37),
    ];
    let pages = &raw mut PAGES;
    for (table, index, entry) in entries {
        // SAFETY: only the bootstrap processor writes the pages, before any CPU runs the guest.
        unsafe { (*pages)[table].0[index as usize] = entry };
    }
    // SAFETY: as above.
    let bytes = unsafe { &mut *(&raw mut (*pages)[CODE]).cast::<[u8; 4096]>() };
    bytes[..GUEST_CODE.len()].copy_from_slice(&GUEST_CODE);
    let soft = SOFT_RIP as usize;
    bytes[soft..soft + SOFT_CODE.len()].copy_from_slice(&SOFT_CODE);
    let set = SET_RIP as usize;
    bytes[set..set + SET_CODE.len()].copy_from_slice(&SET_CODE);
    let spec = SPEC_RIP as usize;
    bytes[spec..spec + SPEC_CODE.len()].copy_from_slice(&SPEC_CODE);
    let filters = &raw mut BITMAPS;
    // SAFETY: as above, for the filter's bitmaps.
    unsafe { (*filters).fill(&Native) };
    BUILT.store(true, Ordering::Release);
}

/// Runs the trivial guest on this CPU, whose data is `cpu`, first from a VMCS shadow of its own
/// and then through hv-virt, with every mitigation that the CPU supports; any failure stops hv.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, before it comes online.
pub unsafe fn run(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees, the CPU isn't online, so nothing else uses its VMX state.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("vmx: CPU {}: not in VMX operation", cpu.index));
    };
    if !BUILT.load(Ordering::Acquire) {
        stop::fatal(|| error!("vmx: CPU {}: the guest isn't built", cpu.index));
    }
    let mitigations = supported();
    // SAFETY: `supported` turns on only what CPUID enumerates, with the CPU's own IA32_SPEC_CTRL,
    // and nothing else in hv writes the MSR. No NMI reaches this CPU while it runs the smoke's
    // guests, so hv's NMI handler never runs with a guest's IA32_SPEC_CTRL here: the bootstrap
    // processor sends its NMI kicks only once every CPU has run them.
    unsafe { vmx.set_mitigations(mitigations) };
    // The CPU's NMI handler runs with the CPU's own value, which its guests run with, and clears
    // the branch history as their exits do, until the CPU takes hv's shared mitigations
    // (`mitigation::apply`).
    nmi::protect_spec_ctrl(cpu, mitigations.spec_ctrl);
    nmi::protect_bhb(cpu, mitigations.clear_bhb);
    info!("vmx: CPU {}: mitigations {mitigations:?}", cpu.index);
    let [mut root, child] = regions(cpu.index, vmx);
    run_vmcs(cpu.index, vmx, &mut root);
    let root = run_virt(cpu.index, vmx, root);
    let root = run_soft(cpu.index, vmx, root, child);
    let given = &raw mut GIVEN;
    // SAFETY: only this CPU uses its entry.
    unsafe { (*given)[cpu.index as usize] = Some(root) };
}

/// Gives the VMCS regions of the CPU with index `index`, `vmx`, to the hardware, once, through hv's
/// handle on it: the root's, in `VMCSS`, and the child's, in `CHILD_VMCSS`, in this order, each
/// with the revision identifier of the CPU's VMCSs.
fn regions(index: u32, vmx: &Cpu) -> [VmcsRegion; 2] {
    let handle = percpu::handle();
    let revision = vmx.caps().revision();
    [&raw mut VMCSS, &raw mut CHILD_VMCSS].map(|regions| {
        // SAFETY: only this CPU uses its regions, and it writes them only here, before it gives
        // them to the hardware.
        let region = unsafe { &mut (*regions)[index as usize] };
        region.0[0] = revision;
        let pa = physical(region as *const Region as u64);
        // SAFETY: the region is a frame of hv's image, which starts with the revision identifier,
        // and which nothing else uses from now on. Trusted premise (`Handle::give`, through
        // `VmcsRegion::new`): the permission covers the frame's 4 KiB at `pa`, with the provenance
        // of physical addresses, and the frame is this CPU's own, which nothing else in hv reaches,
        // and which it gives the hardware once (docs/TRUSTED.md, "The machine").
        unsafe { VmcsRegion::new(&handle, pa, Tracked::assume_new()) }
    })
}

/// Every mitigation that this CPU supports, so that the trampoline takes each of its paths, with
/// hv's IA32_SPEC_CTRL as the CPU holds it.
fn supported() -> Mitigations {
    let edx = leaf_7_edx();
    // CPUID.(EAX=07H,ECX=0):EDX enumerates IA32_SPEC_CTRL with any of bits 26, 27, and 31 (IBRS,
    // STIBP, and SSBD), and IA32_FLUSH_CMD with bit 28.
    let spec_ctrl = edx & 0x8c00_0000 != 0;
    Mitigations {
        // SAFETY: CPUID enumerates the MSR, which reads without side effects.
        spec_ctrl: spec_ctrl.then(|| unsafe { msr::read(IA32_SPEC_CTRL) }),
        flush_l1d: edx & (1 << 28) != 0,
        verw: true,
        fill_rsb: true,
        clear_bhb: Some(BhbClear::Short),
    }
}

/// CPUID.(EAX=07H,ECX=0):EDX, or 0 where the leaf doesn't exist.
fn leaf_7_edx() -> u32 {
    if cpuid(0, 0).eax >= 7 {
        cpuid(7, 0).edx
    } else {
        0
    }
}

/// A guest IA32_SPEC_CTRL that differs from hv's, `host`, in one control that the CPU has (IBRS,
/// STIBP, or SSBD), so that an entry loads it and its exit loads hv's back.
fn guest_spec_ctrl(host: u64) -> u64 {
    let edx = leaf_7_edx();
    let control = if edx & (1 << 26) != 0 {
        1
    } else if edx & (1 << 27) != 0 {
        2
    } else {
        4
    };
    host ^ control
}

/// Another guest IA32_SPEC_CTRL, which differs from `first`: hv's, `host`, with another control
/// that the CPU has flipped, so that it differs from hv's too, or hv's itself where the CPU has one
/// control only.
fn second_spec_ctrl(host: u64, first: u64) -> u64 {
    let edx = leaf_7_edx();
    // CPUID.(EAX=07H,ECX=0):EDX bits 26, 27, and 31 enumerate IBRS, STIBP, and SSBD, which are
    // IA32_SPEC_CTRL bits 0, 1, and 2.
    [(26, 1), (27, 2), (31, 4)]
        .into_iter()
        .filter(|&(bit, _)| edx & (1 << bit) != 0)
        .map(|(_, control)| host ^ control)
        .find(|&value| value != first)
        .unwrap_or(host)
}

/// Checks the IA32_SPEC_CTRL switch from the guest's side on the CPU with index `index`, `vmx`,
/// in `vmcs`: the guest reads the value that its entry loaded, then writes another, which its exit
/// saves while hv gets its own back, and reads that one after the next entry. Without the switch,
/// the guest would read hv's value, and the exit would save nothing.
fn run_spec_ctrl(index: u32, vmx: &mut Cpu, vmcs: &mut Vmcs) {
    let Some(host) = vmx.mitigations().spec_ctrl else {
        return;
    };
    let first = guest_spec_ctrl(host);
    let second = second_spec_ctrl(host, first);
    let mut switch = vmx.switch(true, first);
    vmcs.checked.guest.rip = SPEC_RIP;
    // RDMSR and WRMSR take the MSR in ECX and the value in EDX:EAX.
    vmcs.gprs[1] = u64::from(IA32_SPEC_CTRL);
    vmcs.gprs[2] = 0;
    spec_entry(index, vmx, vmcs, &mut switch);
    let loaded = vmcs.gprs[0] & 0xffff_ffff;
    vmcs.gprs[0] = second;
    vmcs.gprs[2] = 0;
    spec_entry(index, vmx, vmcs, &mut switch);
    let saved = switch.guest_spec_ctrl;
    spec_entry(index, vmx, vmcs, &mut switch);
    let reloaded = vmcs.gprs[0] & 0xffff_ffff;
    if loaded != first || saved != second || reloaded != second {
        stop::fatal(|| {
            error!(
                "vmx: CPU {index}: the guest reads IA32_SPEC_CTRL {loaded:#x}, not {first:#x}; \
                 its exit saves {saved:#x} and its next entry loads {reloaded:#x}, not {second:#x}"
            )
        });
    }
    info!("vmx: CPU {index}: the guest reads its IA32_SPEC_CTRL and keeps the one that it sets");
}

/// A soft-register switch for one of this CPU's runs from a VMCS shadow, which come before those
/// through the CPU's own (`Cpu`).
fn soft_switch() -> SoftSwitch<CpuRegFile> {
    // SAFETY: the runs come one after the other, each with its own, and nothing else of hv's writes
    // the soft registers or enters a guest on this CPU meanwhile.
    SoftSwitch::new(unsafe { CpuRegFile::new() })
}

/// Enters the guest of `vmcs` on the CPU with index `index`, `vmx`, with the guest's
/// IA32_SPEC_CTRL in `switch`, checks that it exits for VMCALL with hv's IA32_SPEC_CTRL back, and
/// moves it past the VMCALL.
fn spec_entry(index: u32, vmx: &mut Cpu, vmcs: &mut Vmcs, switch: &mut Switch) {
    // SAFETY: as for `enter`'s entries. The guest's code also reads and writes IA32_SPEC_CTRL,
    // with values that the CPU accepts: hv's with one of the controls that the CPU has flipped.
    // No CPU changes the test's tables, so its entries need no check of them.
    match unsafe {
        vmx.run_shadow(
            vmcs,
            &filter(),
            switch,
            &mut soft_switch(),
            Tracked::assume_new(),
            &mut Tracked::assume_new(),
        )
    } {
        Ok(exit) if exit.reason == EXIT_VMCALL => {
            // SAFETY: hv's mitigations name IA32_SPEC_CTRL, which reads without side effects.
            let now = unsafe { msr::read(IA32_SPEC_CTRL) };
            if Some(now) != vmx.mitigations().spec_ctrl {
                stop::fatal(|| error!("vmx: CPU {index}: IA32_SPEC_CTRL {now:#x} after the exit"));
            }
            vmcs.checked.guest.rip += u64::from(exit.instruction_length);
        }
        Ok(exit) => stop::fatal(|| error!("vmx: CPU {index}: unexpected exit {exit:?}")),
        Err(not_run) => {
            stop::fatal(|| error!("vmx: CPU {index}: the guest didn't run: {not_run:?}"))
        }
    }
}

/// Checks on the CPU with index `index`, `vmx`, that an entry takes every IA32_DEBUGCTL bit that
/// the CPU took when hv tried it, and that the exit leaves the register 0 for hv (SDM Vol. 3C
/// §30.5.1): the guest of `vmcs` runs with all of them and reads the MSR, natively, with
/// `SPEC_CODE`'s first RDMSR. So neither hv nor a child runs with a bit that the root set. On bare
/// metal, the guest must read what it entered with, but for LBR where that always reads 0
/// (`lbr_reads_zero`). A hypervisor that runs hv may accept a bit and drop it, as KVM does with LBR
/// and BTF, so there the log only says what the guest read.
fn run_debugctl(index: u32, vmx: &mut Cpu, vmcs: &mut Vmcs) {
    let bits = vmx.caps().vmx().debugctl_supported;
    vmcs.checked.guest.debugctl = bits;
    vmcs.checked.guest.rip = SPEC_RIP;
    // RDMSR takes the MSR in ECX and returns its value in EDX:EAX.
    vmcs.gprs[1] = u64::from(IA32_DEBUGCTL);
    enter(index, vmx, vmcs, EXIT_VMCALL);
    let read = vmcs.gprs[0] & 0xffff_ffff;
    let bare_metal = cpuid(1, 0).ecx >> 31 == 0;
    if bare_metal {
        let expected = if lbr_reads_zero() {
            bits & !DEBUGCTL_LBR
        } else {
            bits
        };
        if read != expected {
            stop::fatal(|| {
                error!(
                    "vmx: CPU {index}: the guest enters with IA32_DEBUGCTL {bits:#x}, but reads \
                     {read:#x}, not {expected:#x}"
                )
            });
        }
    }
    // SAFETY: every processor with VMX has the MSR, which reads without side effects.
    let left = unsafe { msr::read(IA32_DEBUGCTL) };
    if left != 0 {
        stop::fatal(|| error!("vmx: CPU {index}: the exit leaves IA32_DEBUGCTL {left:#x}, not 0"));
    }
    info!(
        "vmx: CPU {index}: the guest enters with IA32_DEBUGCTL {bits:#x} and reads {read:#x}, and \
         its exit leaves hv 0"
    );
}

/// Whether this CPU has no model-specific LBRs, as from the 12th generation of Core processors on,
/// so that IA32_DEBUGCTL's LBR reads 0 whatever was written: LBR_FMT, bits 5:0 of
/// IA32_PERF_CAPABILITIES, is 3FH (SDM Vol. 3B §21.4.2, §21.4.3).
fn lbr_reads_zero() -> bool {
    let enumerated = cpuid(1, 0).ecx & (1 << 15) != 0;
    // SAFETY: CPUID.01H:ECX[15] enumerates the MSR, which reads without side effects.
    enumerated && unsafe { msr::read(IA32_PERF_CAPABILITIES) } & 0x3f == 0x3f
}

/// Runs the trivial guest from a VMCS shadow on the CPU with index `index`, `vmx`, in the CPU's
/// VMCS region for the root, `root`, which it leaves clear, and active nowhere.
fn run_vmcs(index: u32, vmx: &mut Cpu, root: &mut VmcsRegion) {
    let caps = vmx.caps();
    let choice = Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        root_vp: true,
        eptp: page(EPT_PML4) | 0x1e,
        vpid: 1,
        io_bitmap_a: bitmaps(),
        io_bitmap_b: bitmaps() + 0x1000,
        msr_bitmap: bitmaps() + 0x2000,
    };
    let (host, host_sysenter_cs) = vmx.host();
    let checked = Checked {
        controls: vmcs::controls(caps, &choice),
        host,
        guest: vmcs::real_mode_guest(caps, CODE_GPA, 0),
    };
    let unchecked = Unchecked {
        rsp: 0,
        guest_sysenter_cs: 0,
        host_sysenter_cs,
        exception_bitmap: 0,
        pf_error_code_mask: 0,
        pf_error_code_match: 0,
        cr0_mask: 0,
        cr0_read_shadow: 0,
        cr4_mask: 0,
        cr4_read_shadow: 0,
        tsc_offset: 0,
        xss_exiting: 0,
    };
    let mut vmcs = Vmcs::new(checked, unchecked);
    // SAFETY: the CPU is in VMX root operation, and the VMCS region is its own, which starts with
    // the revision identifier, and whose VMCS is active nowhere. VMCLEAR leaves it clear, as the
    // new shadow is (SDM Vol. 3C §27.11.3).
    if let Err(failed) = unsafe { vmx.vmclear(root).and_then(|()| vmx.vmptrld(root)) } {
        stop::fatal(|| error!("vmx: CPU {index}: VMCLEAR or VMPTRLD failed: {failed:?}"));
    }
    let exit = enter(index, vmx, &mut vmcs, EXIT_CPUID);
    vmcs.checked.guest.rip += u64::from(exit.instruction_length);
    enter(index, vmx, &mut vmcs, EXIT_VMCALL);
    run_spec_ctrl(index, vmx, &mut vmcs);
    run_debugctl(index, vmx, &mut vmcs);
    // SAFETY: as above, and the VMCS is active on this CPU alone. A block takes the region only
    // once its VMCS is active nowhere (`Block::new`).
    if let Err(failed) = unsafe { vmx.vmclear(root) } {
        stop::fatal(|| error!("vmx: CPU {index}: VMCLEAR failed: {failed:?}"));
    }
}

/// Enters the guest of `vmcs` on the CPU with index `index`, `vmx`, and checks that it exits for
/// `reason`. The trampoline also takes the mitigations that only children's runs get, so that
/// each of its paths runs, and the guest's IA32_SPEC_CTRL differs from hv's, so that the check
/// sees the exit save the guest's value and load hv's back.
fn enter(index: u32, vmx: &mut Cpu, vmcs: &mut Vmcs, reason: u32) -> Exit {
    let launched = vmcs.launched;
    let host = vmx.mitigations().spec_ctrl;
    let guest = host.map_or(0, guest_spec_ctrl);
    let mut switch = vmx.switch(true, guest);
    // SAFETY: the VMCS is current, its host state is this CPU's, and its EPT is none of hv's
    // children's, since hv labels as children's only the tables of its children's VPs, and maps
    // only the guest's code page, which hv labels as a page that it doesn't keep for itself, so
    // that the guest may reach it (`Labels::allowed`). Its bitmaps intercept nothing but writes of
    // the x2APIC ICR, which is safe only because the guest's code is hv's own and runs nothing but
    // CPUID, VMCALL, and an RDMSR of IA32_DEBUGCTL, which reads without side effects. Its controls
    // are `vmcs::controls`' for `run_vmcs`'s choice, so they make NMIs exit (`PIN_ALWAYS`) and name
    // `filter()`'s bitmaps, at `bitmaps()`, as `run_shadow` requires. There's no gate, and the CPU
    // supports the mitigations that `run` turned on and the guest's IA32_SPEC_CTRL. No child ran on
    // this CPU yet, so a fresh soft-register switch describes it: its soft registers are the
    // root's.
    match unsafe {
        vmx.run_shadow(
            vmcs,
            &filter(),
            &mut switch,
            &mut soft_switch(),
            Tracked::assume_new(),
            &mut Tracked::assume_new(),
        )
    } {
        Ok(exit) if exit.reason == reason => {
            if let Some(host) = host {
                // SAFETY: hv's mitigations name IA32_SPEC_CTRL, which reads without side effects.
                let now = unsafe { msr::read(IA32_SPEC_CTRL) };
                if switch.guest_spec_ctrl != guest || now != host {
                    stop::fatal(|| {
                        error!(
                            "vmx: CPU {index}: IA32_SPEC_CTRL {now:#x} after the exit, guest's {:#x}",
                            switch.guest_spec_ctrl
                        )
                    })
                }
            }
            info!(
                "vmx: CPU {index}: guest exit {} after {}",
                exit.reason,
                if launched { "VMRESUME" } else { "VMLAUNCH" }
            );
            exit
        }
        Ok(exit) => stop::fatal(|| error!("vmx: CPU {index}: unexpected exit {exit:?}")),
        Err(NotRun::Failed(failed)) => {
            let number = vmx.instruction_error();
            stop::fatal(|| {
                error!(
                    "vmx: CPU {index}: entry failed: {failed:?}, VM-instruction error {number:?}"
                )
            })
        }
        Err(NotRun::Invalid) => {
            stop::fatal(|| error!("vmx: CPU {index}: the VMCS fails the VM-entry checks"))
        }
        Err(NotRun::Gated) => stop::fatal(|| error!("vmx: CPU {index}: gated without a gate")),
    }
}

/// Runs the trivial guest on the CPU with index `index`, `vmx`, through hv-virt, as hv's generic
/// code does: a block on the CPU's VMCS region for the root, `root`, whose VMCS is active nowhere,
/// and which `load` clears first, with the shared EPT, a filter that intercepts nothing but writes
/// of the x2APIC ICR, and the intercepts that the CPU forces plus NMIs. The CPU checks the block
/// before each entry. Returns the region, whose VMCS is active nowhere again.
fn run_virt(index: u32, vmx: &mut Cpu, root: VmcsRegion) -> VmcsRegion {
    let filter = filter();
    let (host, _) = vmx.host();
    let mut block = Block::new(vmx.caps(), host, root, &filter, false);
    block.set_translation(page(EPT_PML4), 1 + u64::from(index));
    block.set_intercepts(Intercepts {
        nmi: true,
        ..vmx.capabilities().forced
    });
    block.set_reg(Reg::Base(Segment::Cs), CODE_GPA);
    vmx.load(&mut block);
    let mut exits = [VirtExit::Unsupported { reason: 0 }; 2];
    for exit in &mut exits {
        if !vmx.check(&block) {
            stop::fatal(|| error!("vmx: CPU {index}: the block fails the VM-entry checks"));
        }
        // No CPU changes the test's tables, so its entries need no check of them.
        let info = vmx.enter(
            &mut block,
            Tracked::assume_new(),
            &mut Tracked::assume_new(),
        );
        let rip = block.reg(Reg::Rip);
        block.set_reg(Reg::Rip, rip + u64::from(info.insn_len));
        *exit = info.exit;
    }
    vmx.clear(&mut block);
    if exits != [VirtExit::Cpuid, VirtExit::Hypercall] {
        stop::fatal(|| error!("vmx: CPU {index}: hv-virt exits {exits:?}"));
    }
    info!("vmx: CPU {index}: hv-virt exits Cpuid, then Hypercall");
    block.release()
}

/// Checks that hv switches the soft registers (CR2, DR0 to DR3, and DR6) between the root and a
/// child on the CPU with index `index`, `vmx`: a root's guest reads the root's DR0; a child's
/// guest reads the DR0 that hv set for it, then sets another, which the child's block holds after
/// the exit; and a root's guest then reads the root's DR0 again, unchanged. The root's blocks are
/// in the CPU's VMCS region for the root, `root`, and the child's in its region for a child,
/// `child`, whose VMCSs are active nowhere. Returns the root's region, whose VMCS is active nowhere
/// again.
fn run_soft(index: u32, vmx: &mut Cpu, root: VmcsRegion, child: VmcsRegion) -> VmcsRegion {
    let (before, _, root) = read_dr0(index, vmx, root, None);
    // Two values that differ from each other and from the root's DR0.
    let given = before ^ (0x5a5a_0100 | u64::from(index));
    let set = before ^ (0xa5a5_0100 | u64::from(index));
    let (read, saved, _) = read_dr0(index, vmx, child, Some((given, set)));
    if read != given || saved != set {
        stop::fatal(|| {
            error!(
                "vmx: CPU {index}: a child reads DR0 {read:#x} and sets {saved:#x}, not \
                 {given:#x} and {set:#x}"
            )
        });
    }
    let (after, _, root) = read_dr0(index, vmx, root, None);
    if after != before {
        stop::fatal(|| {
            error!("vmx: CPU {index}: the root reads DR0 {after:#x} after a child, not {before:#x}")
        });
    }
    info!("vmx: CPU {index}: a child reads and sets its own DR0, and the root keeps its own");
    root
}

/// Runs a guest through hv-virt in a block on VMCS region `region`, whose VMCS is active nowhere,
/// and returns the DR0 that the guest read, the block's DR0 after the exit, and the region, whose
/// VMCS is active nowhere again. With `Some((given, set))` in `child`, it's a child's block, with
/// DR0 = `given` and EBX = `set`, whose guest runs `SET_CODE`, which reads DR0 and then sets it to
/// `set`; otherwise it's the root's, whose guest runs `SOFT_CODE`, which only reads DR0.
fn read_dr0(
    index: u32,
    vmx: &mut Cpu,
    region: VmcsRegion,
    child: Option<(u64, u64)>,
) -> (u64, u64, VmcsRegion) {
    let filter = filter();
    let (host, _) = vmx.host();
    let mut block = Block::new(vmx.caps(), host, region, &filter, child.is_some());
    let intercepts = Intercepts {
        nmi: true,
        ..vmx.capabilities().forced
    };
    let rip = match child {
        Some((given, set)) => {
            block.set_translation(page(EPT_PML4), 0x100 + u64::from(index));
            block.set_intercepts(intercepts.for_child());
            block.set_cr_ownership(
                Owned {
                    mask: CHILD_CR0,
                    shadow: 0,
                },
                Owned {
                    mask: CHILD_CR4 | CHILD_MCE,
                    shadow: 0,
                },
            );
            block.set_reg(Reg::Cr4, block.reg(Reg::Cr4) | CHILD_MCE);
            block.set_reg(Reg::Dr(0), given);
            block.set_reg(Reg::Gpr(3), set);
            SET_RIP
        }
        None => {
            block.set_translation(page(EPT_PML4), 1 + u64::from(index));
            block.set_intercepts(intercepts);
            SOFT_RIP
        }
    };
    block.set_reg(Reg::Base(Segment::Cs), CODE_GPA);
    block.set_reg(Reg::Rip, rip);
    vmx.load(&mut block);
    if !vmx.check(&block) {
        stop::fatal(|| error!("vmx: CPU {index}: the DR0 block fails the VM-entry checks"));
    }
    let info = vmx.enter(
        &mut block,
        Tracked::assume_new(),
        &mut Tracked::assume_new(),
    );
    let (read, dr0) = (block.reg(Reg::Gpr(0)) & 0xffff_ffff, block.reg(Reg::Dr(0)));
    vmx.clear(&mut block);
    if info.exit != VirtExit::Hypercall {
        stop::fatal(|| error!("vmx: CPU {index}: the DR0 guest exits {:?}", info.exit));
    }
    (read, dr0, block.release())
}

/// Adopts the capabilities that the CPUs share on the bootstrap processor, `cpu`, as every CPU
/// does before it runs guests (`vmx::shared`), and runs the guest through hv-virt with them.
///
/// # Safety
///
/// `cpu` is the bootstrap processor's data, which runs this after `vmx::share`, and nothing else
/// holds its VMX state.
pub unsafe fn adopt(cpu: &PerCpu) {
    let Some(shared) = vmx::shared() else {
        stop::fatal(|| error!("vmx: the CPUs share no capabilities"));
    };
    // SAFETY: as the caller guarantees.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("vmx: CPU {}: not in VMX operation", cpu.index));
    };
    let given = &raw mut GIVEN;
    // SAFETY: only this CPU uses its entry.
    let Some(root) = (unsafe { (*given)[cpu.index as usize].take() }) else {
        stop::fatal(|| error!("vmx: CPU {}: no VMCS region for the root", cpu.index));
    };
    vmx.share(shared, vmx::debugctl());
    info!(
        "vmx: CPU {}: adopts the capabilities that the CPUs share",
        cpu.index
    );
    let root = run_virt(cpu.index, vmx, root);
    // SAFETY: as above.
    unsafe { (*given)[cpu.index as usize] = Some(root) };
}
