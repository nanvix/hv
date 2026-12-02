// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX smoke test, the test hook of the `vmx-smoke` scenario: VMXON on the bootstrap
//! processor, then a trivial real-mode guest that exits at a CPUID (VMLAUNCH) and, resumed past
//! it, at a VMCALL (VMRESUME). Its frames are the last ones of hv's pool, which the entry identity
//! map maps (validation checked that it covers RAM); hv's boot allocator hands out the pool from
//! its start.

use core::arch::asm;
use core::ptr;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::info::Layout;
use hv_intrinsics::vmx::{InveptType, invept};
use hv_vmx::caps::Caps;
use hv_vmx::cpu::{self, HostTables};
use hv_vmx::run::{self, Exit, NotRun};
use hv_vmx::vmcs::{self, Checked, Choice, Unchecked, Vmcs};

use crate::log::{error, info};
use crate::stop;

/// The frames that the test uses, in this order from the end of hv's pool.
const VMXON: u64 = 0;
const VMCS: u64 = 1;
const EPT_PML4: u64 = 2;
const EPT_PDPT: u64 = 3;
const EPT_PD: u64 = 4;
const EPT_PT: u64 = 5;
const IO_BITMAP_A: u64 = 6;
const IO_BITMAP_B: u64 = 7;
const MSR_BITMAP: u64 = 8;
const CODE: u64 = 9;
const FRAMES: u64 = 10;

/// The guest's code, at the start of its frame: CPUID, VMCALL, then a loop.
const GUEST_CODE: [u8; 7] = [0x0f, 0xa2, 0x0f, 0x01, 0xc1, 0xeb, 0xfe];

/// The basic exit reasons that the guest causes (SDM Vol. 3D Appendix C).
const EXIT_CPUID: u32 = 10;
const EXIT_VMCALL: u32 = 18;

/// Runs the smoke test in the frames at the end of `layout`'s pool; any failure stops hv.
pub fn run(layout: &Layout) {
    let caps = match cpu::prepare() {
        Ok(caps) => caps,
        Err(unusable) => stop::fatal(|| error!("vmx: unusable: {unusable:?}")),
    };
    let pool = layout.pool;
    if pool.end - pool.start < FRAMES {
        stop::fatal(|| error!("vmx: the pool has fewer than {FRAMES} frames"));
    }
    let first = (pool.end - FRAMES) * PAGE_SIZE;
    let frame = |i: u64| first + i * PAGE_SIZE;
    // SAFETY: the test owns the last frames of hv's pool, which the entry identity map maps.
    unsafe {
        ptr::write_bytes(first as *mut u8, 0, (FRAMES * PAGE_SIZE) as usize);
        (frame(VMXON) as *mut u32).write(caps.revision());
        (frame(VMCS) as *mut u32).write(caps.revision());
        ptr::copy_nonoverlapping(
            GUEST_CODE.as_ptr(),
            frame(CODE) as *mut u8,
            GUEST_CODE.len(),
        );
    }
    // SAFETY: `prepare` succeeded, and the VMXON frame starts with the revision identifier.
    if let Err(unusable) = unsafe { cpu::enable(frame(VMXON)) } {
        stop::fatal(|| error!("vmx: unusable: {unusable:?}"));
    }
    info!("vmx: VMXON, revision {}", caps.revision());
    let eptp = identity_ept(&frame, frame(CODE));
    if invept(InveptType::AllContext, 0).is_err() {
        stop::fatal(|| error!("vmx: INVEPT failed"));
    }
    let choice = Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        eptp,
        vpid: 1,
        io_bitmap_a: frame(IO_BITMAP_A),
        io_bitmap_b: frame(IO_BITMAP_B),
        msr_bitmap: frame(MSR_BITMAP),
    };
    let checked = Checked {
        controls: vmcs::controls(&caps, &choice),
        host: cpu::host_state(&host_tables()),
        guest: vmcs::real_mode_guest(&caps, frame(CODE), 0),
    };
    let unchecked = Unchecked {
        rsp: 0,
        guest_sysenter_cs: 0,
        host_sysenter_cs: cpu::host_sysenter_cs(),
        exception_bitmap: 0,
        pf_error_code_mask: 0,
        pf_error_code_match: 0,
        cr0_mask: 0,
        cr0_read_shadow: 0,
        cr4_mask: 0,
        cr4_read_shadow: 0,
    };
    let mut vmcs = Vmcs::new(frame(VMCS), checked, unchecked);
    // SAFETY: VMX root operation is on, and the VMCS frame is hv's and starts with the revision.
    if let Err(failed) = unsafe { run::load(&mut vmcs) } {
        stop::fatal(|| error!("vmx: VMCLEAR or VMPTRLD failed: {failed:?}"));
    }
    let exit = enter(&caps, &mut vmcs, EXIT_CPUID);
    vmcs.checked.guest.rip += u64::from(exit.instruction_length);
    enter(&caps, &mut vmcs, EXIT_VMCALL);
    info!("vmx: trivial guest done");
}

/// Enters the guest of `vmcs` and checks that it exits for `reason`.
fn enter(caps: &Caps, vmcs: &mut Vmcs, reason: u32) -> Exit {
    let launched = vmcs.launched;
    // SAFETY: the VMCS is current, its host state is this processor's, and its EPT maps only the
    // guest's code frame.
    match unsafe { run::run(caps, vmcs) } {
        Ok(exit) if exit.reason == reason => {
            info!(
                "vmx: guest exit {} after {}",
                exit.reason,
                if launched { "VMRESUME" } else { "VMLAUNCH" }
            );
            exit
        }
        Ok(exit) => stop::fatal(|| error!("vmx: unexpected exit {exit:?}")),
        Err(NotRun::Failed(failed)) => {
            let number = run::instruction_error();
            stop::fatal(|| error!("vmx: entry failed: {failed:?}, VM-instruction error {number:?}"))
        }
        Err(NotRun::Invalid) => stop::fatal(|| error!("vmx: the VMCS fails the VM-entry checks")),
    }
}

/// Builds a 4-level EPT in the test's frames that maps the 4-KByte frame `page` to itself,
/// readable, writable, executable, and write-back, and returns its EPT pointer.
fn identity_ept(frame: &dyn Fn(u64) -> u64, page: u64) -> u64 {
    let entries = [
        (EPT_PML4, (page >> 39) & 0x1ff, frame(EPT_PDPT) | 0x7),
        (EPT_PDPT, (page >> 30) & 0x1ff, frame(EPT_PD) | 0x7),
        (EPT_PD, (page >> 21) & 0x1ff, frame(EPT_PT) | 0x7),
        (EPT_PT, (page >> 12) & 0x1ff, page | 0x37),
    ];
    for (table, index, entry) in entries {
        // SAFETY: the tables are the test's zeroed frames, identity-mapped.
        unsafe { ((frame(table) + index * 8) as *mut u64).write(entry) };
    }
    frame(EPT_PML4) | 0x1e
}

/// The selectors and bases of the current GDT, IDT, and TSS.
fn host_tables() -> HostTables {
    let mut gdtr = [0u8; 10];
    let mut idtr = [0u8; 10];
    let (cs, ss, ds, es, fs, gs, tr): (u16, u16, u16, u16, u16, u16, u16);
    // SAFETY: these instructions only store the descriptor-table registers and selectors.
    unsafe {
        asm!("sgdt [{}]", in(reg) gdtr.as_mut_ptr(), options(nostack, preserves_flags));
        asm!("sidt [{}]", in(reg) idtr.as_mut_ptr(), options(nostack, preserves_flags));
        asm!(
            "mov {0:x}, cs", "mov {1:x}, ss", "mov {2:x}, ds", "mov {3:x}, es",
            "mov {4:x}, fs", "mov {5:x}, gs", "str {6:x}",
            out(reg) cs, out(reg) ss, out(reg) ds, out(reg) es, out(reg) fs, out(reg) gs,
            out(reg) tr, options(nomem, nostack, preserves_flags),
        );
    }
    let base = |r: [u8; 10]| u64::from_le_bytes([r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9]]);
    let gdtr_base = base(gdtr);
    // SAFETY: the TSS descriptor that TR selects is in the GDT, in hv's image.
    let [low, high] = unsafe { ptr::read((gdtr_base + u64::from(tr)) as *const [u64; 2]) };
    let tr_base = ((low >> 16) & 0xff_ffff) | ((low >> 56) << 24) | (high << 32);
    HostTables {
        cs,
        ss,
        ds,
        es,
        fs,
        gs,
        tr,
        tr_base,
        gdtr_base,
        idtr_base: base(idtr),
    }
}
