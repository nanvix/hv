// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX smoke test, the test hook of the `vmx-smoke` scenario: every CPU in VMX root operation
//! runs a trivial real-mode guest that exits at a CPUID (VMLAUNCH) and, resumed past it, at a
//! VMCALL (VMRESUME). The CPUs share the guest's code page, an EPT that maps only that page, at a
//! low guest-physical address, and empty I/O and MSR bitmaps, all in hv's image, and each CPU has a
//! VMCS of its own, with the host state that the CPU took as it entered VMX operation. The
//! bootstrap processor builds the shared pages and runs the guest itself, on hv's page tables,
//! before it starts the APs, which run the guest as they start, one at a time.

use core::sync::atomic::{AtomicBool, Ordering};

use hv_vmx::caps::Caps;
use hv_vmx::cpu::Region;
use hv_vmx::run::{self, Exit, NotRun, SoftSwitch};
use hv_vmx::vmcs::{self, Checked, Choice, Unchecked, Vmcs};

use crate::log::{error, info};
use crate::percpu::{MAX_CPUS, PerCpu};
use crate::stop;
use crate::vmx::physical;

/// A 4-KByte page of the shared guest setup.
#[repr(C, align(4096))]
struct Page([u64; 512]);

/// The pages that the CPUs share, in this order.
const EPT_PML4: usize = 0;
const EPT_PDPT: usize = 1;
const EPT_PD: usize = 2;
const EPT_PT: usize = 3;
const IO_BITMAP_A: usize = 4;
const IO_BITMAP_B: usize = 5;
const MSR_BITMAP: usize = 6;
const CODE: usize = 7;

static mut PAGES: [Page; 8] = [const { Page([0; 512]) }; 8];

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

/// The physical address of shared page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// Builds the guest's code page and its EPT: a 4-level walk that maps guest-physical `CODE_GPA` to
/// the code page, readable, writable, executable, and write-back. The bitmaps stay empty, so
/// nothing that the guest does exits but its CPUID and its VMCALL. The bootstrap processor calls
/// this once, after `vmx::locate` and before it starts the APs.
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
    BUILT.store(true, Ordering::Release);
}

/// Runs the trivial guest on this CPU, whose data is `cpu`; any failure stops hv.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this.
pub unsafe fn run(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees, this is the CPU's own data.
    let Some(vmx) = (unsafe { cpu.vmx() }) else {
        stop::fatal(|| error!("vmx: CPU {}: not in VMX operation", cpu.index));
    };
    if !BUILT.load(Ordering::Acquire) {
        stop::fatal(|| error!("vmx: CPU {}: the guest isn't built", cpu.index));
    }
    let caps = vmx.caps();
    let regions = &raw mut VMCSS;
    // SAFETY: only this CPU uses its VMCS region.
    let region = unsafe { &mut (*regions)[cpu.index as usize] };
    region.0[0] = caps.revision();
    let pa = physical(region as *const Region as u64);
    let choice = Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        user_wait: true,
        eptp: page(EPT_PML4) | 0x1e,
        vpid: 1,
        io_bitmap_a: page(IO_BITMAP_A),
        io_bitmap_b: page(IO_BITMAP_B),
        msr_bitmap: page(MSR_BITMAP),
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
        stop::fatal(|| {
            error!(
                "vmx: CPU {}: VMCLEAR or VMPTRLD failed: {failed:?}",
                cpu.index
            )
        });
    }
    let exit = enter(cpu, caps, &mut vmcs, EXIT_CPUID);
    vmcs.checked.guest.rip += u64::from(exit.instruction_length);
    enter(cpu, caps, &mut vmcs, EXIT_VMCALL);
}

/// Enters the guest of `vmcs` on `cpu` and checks that it exits for `reason`.
fn enter(cpu: &PerCpu, caps: &Caps, vmcs: &mut Vmcs, reason: u32) -> Exit {
    let launched = vmcs.launched;
    // SAFETY: the VMCS is current, its host state is this CPU's, and its EPT maps only the
    // guest's code page. No child ran on this CPU yet, so a fresh switch describes its soft
    // registers: they're the root's.
    match unsafe { run::run(caps, vmcs, &mut SoftSwitch::new(), false) } {
        Ok(exit) if exit.reason == reason => {
            info!(
                "vmx: CPU {}: guest exit {} after {}",
                cpu.index,
                exit.reason,
                if launched { "VMRESUME" } else { "VMLAUNCH" }
            );
            exit
        }
        Ok(exit) => stop::fatal(|| error!("vmx: CPU {}: unexpected exit {exit:?}", cpu.index)),
        Err(NotRun::Failed(failed)) => {
            let number = run::instruction_error();
            stop::fatal(|| {
                error!(
                    "vmx: CPU {}: entry failed: {failed:?}, VM-instruction error {number:?}",
                    cpu.index
                )
            })
        }
        Err(NotRun::Invalid) => {
            stop::fatal(|| error!("vmx: CPU {}: the VMCS fails the VM-entry checks", cpu.index))
        }
    }
}
