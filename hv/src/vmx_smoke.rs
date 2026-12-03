// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX smoke test, the test hook of the `vmx-smoke` scenario: every CPU in VMX root operation
//! runs a trivial real-mode guest that exits at a CPUID (VMLAUNCH) and, resumed past it, at a
//! VMCALL (VMRESUME). It runs it twice: from a VMCS shadow of its own (`hv_vmx::run`), and then
//! through hv-virt's `ControlBlock` and `Processor`, as hv's generic code does. The CPUs share the
//! guest's code page, an EPT that maps only that page, at a low guest-physical address, and I/O and
//! MSR bitmaps that intercept nothing, all in hv's image, and each CPU has a VMCS region of its
//! own, with the host state that the CPU took as it entered VMX operation. The bootstrap processor
//! builds the shared pages and runs the guest itself, on hv's page tables, before it starts the
//! APs, which run the guest as they start, one at a time.

use core::sync::atomic::{AtomicBool, Ordering};

use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::msr;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::exit::Exit as VirtExit;
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::{Reg, Segment};
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::{BhbClear, Cpu, Mitigations, Region};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vmx::run::{self, Exit, NotRun};
use hv_vmx::vmcs::{self, Checked, Choice, Unchecked, Vmcs};

use crate::log::{error, info};
use crate::nmi;
use crate::percpu::{MAX_CPUS, PerCpu};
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

/// The I/O and MSR bitmaps that the CPUs share, which intercept nothing.
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// The CPUs' VMCS regions, by CPU index.
static mut VMCSS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// The bootstrap processor has built the shared pages.
static BUILT: AtomicBool = AtomicBool::new(false);

/// The guest's code, at the start of its page: CPUID, VMCALL, then a loop.
const GUEST_CODE: [u8; 7] = [0x0f, 0xa2, 0x0f, 0x01, 0xc1, 0xeb, 0xfe];

/// The guest-physical address of the guest's code page, which is its real-mode CS base: VM entry
/// requires that base to fit in 32 bits, and hv's image may be anywhere.
const CODE_GPA: u64 = 0x1000;

/// The basic exit reasons that the guest causes (SDM Vol. 3D Appendix C).
const EXIT_CPUID: u32 = 10;
const EXIT_VMCALL: u32 = 18;

/// IA32_SPEC_CTRL (SDM Vol. 4).
const IA32_SPEC_CTRL: u32 = 0x48;

/// The physical address of shared page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// The physical address of the shared bitmaps: I/O bitmap A, then B, then the MSR bitmap.
fn bitmaps() -> u64 {
    physical(&raw const BITMAPS as u64)
}

/// A filter policy that intercepts no MSR and no port.
struct Native;

impl FilterPolicy for Native {
    fn msr_exits(&self, _msr: u32, _write: bool) -> bool {
        false
    }

    fn port_exits(&self, _port: u16) -> bool {
        false
    }
}

/// Builds the guest's code page and its EPT: a 4-level walk that maps guest-physical `CODE_GPA` to
/// the code page, readable, writable, executable, and write-back. The bitmaps intercept nothing,
/// so nothing that the guest does exits but its CPUID and its VMCALL. The bootstrap processor
/// calls this once, after `vmx::locate` and before it starts the APs.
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
/// `cpu` is the data of the CPU that runs this, before any other CPU may read its VMX state: an AP
/// before it comes online, and the bootstrap processor before `vmx::share`.
pub unsafe fn run(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees, nothing else uses the CPU's VMX state: an AP isn't online,
    // and no AP reads the bootstrap processor's.
    let Some(vmx) = (unsafe { cpu.vmx_mut() }) else {
        stop::fatal(|| error!("vmx: CPU {}: not in VMX operation", cpu.index));
    };
    if !BUILT.load(Ordering::Acquire) {
        stop::fatal(|| error!("vmx: CPU {}: the guest isn't built", cpu.index));
    }
    let mitigations = supported();
    // SAFETY: `supported` turns on only what CPUID enumerates, with the CPU's own IA32_SPEC_CTRL,
    // and nothing else in hv writes the MSR.
    unsafe { vmx.set_mitigations(mitigations) };
    // The bootstrap processor runs this before any AP starts, and every CPU holds the same value,
    // so hv's NMI handler runs with it until the mitigations are shared.
    if let (0, Some(value)) = (cpu.index, mitigations.spec_ctrl) {
        nmi::protect_spec_ctrl(value);
    }
    info!("vmx: CPU {}: mitigations {mitigations:?}", cpu.index);
    run_vmcs(cpu.index, vmx);
    run_virt(cpu.index, vmx);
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

/// Runs the trivial guest from a VMCS shadow on the CPU with index `index`, `vmx`.
fn run_vmcs(index: u32, vmx: &Cpu) {
    let caps = vmx.caps();
    let regions = &raw mut VMCSS;
    // SAFETY: only this CPU uses its VMCS region.
    let region = unsafe { &mut (*regions)[index as usize] };
    region.0[0] = caps.revision();
    let pa = physical(region as *const Region as u64);
    let choice = Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        user_wait: true,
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
    let mut vmcs = Vmcs::new(pa, checked, unchecked);
    // SAFETY: the CPU is in VMX root operation, and the VMCS region is its own and starts with
    // the revision identifier.
    if let Err(failed) = unsafe { run::load(&mut vmcs) } {
        stop::fatal(|| error!("vmx: CPU {index}: VMCLEAR or VMPTRLD failed: {failed:?}"));
    }
    let exit = enter(index, vmx, &mut vmcs, EXIT_CPUID);
    vmcs.checked.guest.rip += u64::from(exit.instruction_length);
    enter(index, vmx, &mut vmcs, EXIT_VMCALL);
}

/// Enters the guest of `vmcs` on the CPU with index `index`, `vmx`, and checks that it exits for
/// `reason`. The trampoline also takes the mitigations that only children's runs get, so that
/// each of its paths runs, and the guest's IA32_SPEC_CTRL differs from hv's, so that the check
/// sees the exit save the guest's value and load hv's back.
fn enter(index: u32, vmx: &Cpu, vmcs: &mut Vmcs, reason: u32) -> Exit {
    let launched = vmcs.launched;
    let host = vmx.mitigations().spec_ctrl;
    let guest = host.map_or(0, guest_spec_ctrl);
    let mut switch = vmx.switch(true, guest);
    // SAFETY: the VMCS is current, its host state is this CPU's, and its EPT maps only the
    // guest's code page. There's no gate, and the CPU supports the mitigations that `run` turned
    // on and the guest's IA32_SPEC_CTRL.
    match unsafe { run::run(vmx.caps(), vmcs, None, &mut switch) } {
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
            let number = run::instruction_error();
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
/// code does: a block on the CPU's VMCS region, which `load` clears first, with the shared EPT, a
/// filter that intercepts nothing, and the intercepts that the CPU forces plus NMIs. The CPU
/// checks the block before each entry.
fn run_virt(index: u32, vmx: &mut Cpu) {
    let regions = &raw const VMCSS;
    // SAFETY: only the address is taken.
    let pa = physical(unsafe { &raw const (*regions)[index as usize] } as u64);
    let filters = &raw const BITMAPS;
    // SAFETY: the bitmaps don't change once the bootstrap processor has built them, and they're in
    // hv's image, at `bitmaps()`.
    let filter = unsafe { Filter::new(&*filters, bitmaps()) };
    let (host, _) = vmx.host();
    // SAFETY: the region is this CPU's VMCS region, which starts with the revision identifier, and
    // no other block uses it.
    let mut block = unsafe { Block::new(vmx.caps(), host, pa, &filter, false) };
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
        let info = vmx.enter(&mut block);
        let rip = block.reg(Reg::Rip);
        block.set_reg(Reg::Rip, rip + u64::from(info.insn_len));
        *exit = info.exit;
    }
    vmx.clear(&mut block);
    if exits != [VirtExit::Cpuid, VirtExit::Hypercall] {
        stop::fatal(|| error!("vmx: CPU {index}: hv-virt exits {exits:?}"));
    }
    info!("vmx: CPU {index}: hv-virt exits Cpuid, then Hypercall");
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
    vmx.share(shared);
    info!(
        "vmx: CPU {}: adopts the capabilities that the CPUs share",
        cpu.index
    );
    run_virt(cpu.index, vmx);
}
