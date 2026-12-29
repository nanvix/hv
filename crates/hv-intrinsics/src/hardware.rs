// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hardware that hv runs on: an abstract model of its state, what each privileged instruction
//! does to that state, and the wrappers that execute those instructions.
//!
//! The model, [`State`], holds what hv's safety rests on: each processor's control and debug
//! registers, the MSRs that hv relies on, its descriptor-table registers, what it's running, and
//! the guest mappings that it caches; the VMCSs; and memory as the hardware reads it. A transition
//! is a method of `State` that relates the state before a step to the state after it. hv takes a
//! step by executing a privileged instruction, through the wrapper here that names the step's
//! transition; the hardware takes steps of its own in between (`State::environment`), as a guest
//! runs, exits, or caches mappings, or an application processor starts.
//!
//! The hardware reads, and sometimes writes, memory that hv must leave alone while it does: page
//! tables, a VMCS, a VMCB. The ghost token [`Hardware`] holds the state together with the raw
//! permission to each region of memory that the hardware owns, so that hv can't reach a region
//! while the hardware owns it. hv's entry point takes the token and the permission to the rest of
//! physical memory from [`boot`].
//!
//! Every privileged instruction that hv and hvloader execute is in this file: `cargo xtask
//! trust-report` fails if one appears in another file, other than the guest code that hv only
//! hands to a guest, which docs/TRUSTED.md lists ("Privileged instructions").
//!
//! The wrappers of the VM instructions take the token, and require that the isolation theorems
//! hold (`State::inv`: T1, T2, T3, T4, T5, and T10) and that the instruction keeps them
//! (`isolation`); hv executes them only through `machine`, which keeps the token in an atomic
//! invariant and proves both at each call. The other wrappers don't take the token: each one's
//! documentation names the transition that models it, and the models document what they leave
//! out. Each of those transitions changes only the processors, as hv's steps without the token
//! may (`State::hv_reg_step`, `proofs::lemma_register_steps`), which keeps the theorems
//! (`isolation::proofs::lemma_hv_reg_step`).

use core::arch::{asm, naked_asm};
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::AtomicU32;

use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

use hv_hwspec::addr::{FrameNumber, PhysAddr, PhysMem};
use hv_hwspec::ept::EptCaps;
use hv_hwspec::svm::npt::NptCaps;
use hv_hwspec::svm::tlb::SvmTlbState;
use hv_hwspec::tlb::TlbState;

use crate::msr::Written;
#[cfg(verus_only)]
use crate::msr::{switched, writable};
#[cfg(verus_only)]
use crate::port::touches_config;
use crate::svm::{Entry as SvmEntry, Gprs as SvmGprs, Kick, Switch as SvmSwitch};
use crate::vmx::{
    Entry as VmxEntry, Gprs as VmxGprs, InveptType, InvvpidType, Switch as VmxSwitch, VmFail,
};
#[cfg(verus_only)]
use crate::vmx::{gave, invept_ran, invvpid_ran, wrote};
#[cfg(verus_only)]
use hv_hwspec::addr::{AccessKind, frame_number};
#[cfg(verus_only)]
use hv_hwspec::apic::{DeliveryMode, icr_delivery_mode, icr_vector, ipi_addresses};
#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::cr::cr0_after_mov;
#[cfg(verus_only)]
use hv_hwspec::svm::intercepts::{map_base, map_bit, msrpm_bit, msrpm_range};
#[cfg(verus_only)]
use hv_hwspec::svm::tlb::{
    SvmTlbContext, npt_walk_may_write, svm_may_access, svm_tlb_evicts, svm_tlb_fill, vmrun_tlb,
};
#[cfg(verus_only)]
use hv_hwspec::svm::vmrun::MSRPM_SIZE;
#[cfg(verus_only)]
use hv_hwspec::tlb::{self, TlbContext, may_access, tlb_evicts, tlb_fill, vmx_transition};
#[cfg(verus_only)]
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled};
#[cfg(verus_only)]
use hv_hwspec::vmx::exits::msr_access_exits;
#[cfg(verus_only)]
use vstd::raw_ptr::Provenance;
#[cfg(verus_only)]
use vstd::set_lib::set_int_range;

#[cfg(verus_keep_ghost)]
pub mod isolation;
pub mod machine;
#[cfg(verus_keep_ghost)]
pub mod proofs;

/// The memory operand of `lgdt` and `lidt` (SDM Vol. 3A §3.5.1).
#[repr(C, packed)]
struct TableRegister {
    limit: u16,
    base: u64,
}

/// The MSRs that the VMX and SVM trampolines and the NMI entry write, beside the x2APIC's ICR
/// (SDM Vol. 4; APM Vol. 2): IA32_SPEC_CTRL; IA32_FLUSH_CMD, whose bit 0 (L1D_FLUSH) writes back
/// and invalidates the L1 data cache; IA32_PRED_CMD, whose bit 0 (IBPB) flushes the indirect branch
/// predictors; and IA32_DEBUGCTL.
pub const IA32_SPEC_CTRL: u32 = 0x48;
const IA32_FLUSH_CMD: u32 = 0x10b;
const IA32_PRED_CMD: u32 = 0x49;
const IA32_DEBUGCTL: u32 = 0x1d9;

/// The low half of an ICR value that sends an NMI (delivery mode 100b, bits 10:8) to the x2APIC ID
/// in the high half, in physical destination mode and without a shorthand.
const ICR_NMI: u32 = 0x400;

/// A selector's table indicator (bit 2), which picks the LDT over the GDT.
const SELECTOR_TI: u32 = 1 << 2;

// The trampolines address register n of `VmxGprs` and `SvmGprs` as `[reg + 8 * n]`: the registers
// are their only field, in register-number order.
const _: () = assert!(core::mem::size_of::<VmxGprs>() == 16 * 8 && offset_of!(VmxGprs, regs) == 0);
const _: () = assert!(core::mem::size_of::<SvmGprs>() == 16 * 8 && offset_of!(SvmGprs, regs) == 0);

/// An operand of `lgdt` or `lidt` in the AP trampoline's parameters: a limit and a base. The
/// trampoline loads them in real mode, which takes 24 bits of the base: the page is below 1 MiB.
#[repr(C, packed)]
pub struct ApTableRegister {
    pub limit: u16,
    pub base: u32,
}

/// An operand of an indirect far jump in the AP trampoline's parameters: an offset and a selector.
#[repr(C, packed)]
pub struct ApFar {
    pub offset: u32,
    pub selector: u16,
}

/// What the AP trampoline (`ap_trampoline!`) reads, at the end of its page.
#[repr(C)]
pub struct ApParameters {
    pub gdt: [u64; 4],
    /// The bootstrap processor's CR0 and CR4, and the bits of its IA32_EFER, which the AP takes
    /// over, and the startup page tables' root.
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    /// The AP's stack, and its entry point and the arguments of the call.
    pub stack: u64,
    pub entry: u64,
    pub arg: u64,
    pub root: u64,
    pub gdtr: ApTableRegister,
    /// An empty IDT: an exception before hv's IDT is loaded shuts the processor down.
    pub idtr: ApTableRegister,
    /// The code's 32-bit and 64-bit parts.
    pub far32: ApFar,
    pub far64: ApFar,
}

/// The AP trampoline parameters' offset in its page, which they end.
pub const AP_PARAMETERS: usize = 0x1000 - size_of::<ApParameters>();

/// The AP trampoline's temporary GDT: a 32-bit code segment, a data segment, and a 64-bit code
/// segment, all flat; and their selectors.
pub const AP_GDT: [u64; 4] = [
    0,
    0x00cf_9b00_0000_ffff,
    0x00cf_9300_0000_ffff,
    0x00af_9b00_0000_ffff,
];
pub const AP_CODE32: u16 = 0x08;
pub const AP_DATA: u16 = 0x10;
pub const AP_CODE64: u16 = 0x18;

// The model reads the parameters where they are (`AP_CR0` and on, `ap_started`): the operands of
// LGDT and LIDT in the words at `AP_TABLES` and `AP_IDTR_BASE`, with each base after its limit.
const _: () = assert!(
    AP_PARAMETERS + offset_of!(ApParameters, cr0) == AP_CR0 as usize
        && AP_PARAMETERS + offset_of!(ApParameters, cr3) == AP_CR3 as usize
        && AP_PARAMETERS + offset_of!(ApParameters, cr4) == AP_CR4 as usize
        && AP_PARAMETERS + offset_of!(ApParameters, efer) == AP_EFER as usize
        && AP_PARAMETERS + offset_of!(ApParameters, gdtr) == AP_TABLES as usize
        && AP_PARAMETERS + offset_of!(ApParameters, idtr) == AP_TABLES as usize + 6
        && offset_of!(ApTableRegister, base) == 2
        && AP_PARAMETERS + offset_of!(ApParameters, idtr) + 2 == AP_IDTR_BASE as usize
);

verus! {

// For `lemma_overlap`, which needs a physical address to fit in a `usize`. The plain build's
// expansion of the directive has braces that rustc deems unneeded.
#[cfg_attr(not(verus_keep_ghost), allow(unused_braces))]
global size_of usize == 8;

/// A processor, by its x2APIC ID.
pub type CpuId = u32;

/// A descriptor-table register, GDTR or IDTR: the table's linear base address and its limit (SDM
/// Vol. 3A §2.4.1, §2.4.3).
pub ghost struct DescriptorTable {
    pub base: u64,
    pub limit: u16,
}

/// The host state that VMRUN saves in the host save area and #VMEXIT loads back (APM §15.5.1,
/// §15.6), as far as the model tracks it.
pub ghost struct Saved {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    pub gdtr: DescriptorTable,
    pub idtr: DescriptorTable,
}

/// A processor's VMX operation (SDM Vol. 3C §27.1, §27.11.5): the physical address of its VMXON
/// region, and that of its current VMCS, if it has one.
pub ghost struct VmxOperation {
    pub vmxon: PhysAddr,
    pub current: Option<PhysAddr>,
}

/// The VMCB controls that the model tracks, as VMRUN reads them (APM §15.5.1, Appendix B): the
/// guest's ASID and the TLB control, whether nested paging is on and its N_CR3, whether the MSR
/// permission map applies and where it is, and whether XSETBV, physical interrupts (INTR), and
/// NMIs are intercepted.
pub ghost struct SvmControls {
    pub asid: u32,
    pub tlb_control: u8,
    pub nested: bool,
    pub ncr3: u64,
    pub msr_prot: bool,
    pub msrpm: PhysAddr,
    pub xsetbv: bool,
    pub intr: bool,
    pub nmi: bool,
}

/// What a processor runs.
pub ghost enum Activity {
    /// The firmware: an application processor that hv hasn't started.
    Firmware,
    /// Nothing, waiting for a start-up IPI after an INIT (SDM Vol. 3A §11.4.4).
    WaitForSipi,
    /// The AP trampoline (`ap_trampoline!`), which a start-up IPI with vector `vector` started at
    /// physical address `vector * 1000H`, and which ends in hv.
    Starting { vector: u8 },
    /// hv, outside VMX operation or in VMX root operation.
    Host,
    /// A guest in VMX non-root operation, with the processor's current VMCS.
    Guest,
    /// A guest under SVM (APM §15.5): `vmrun_guest` ran the VMCB at `vmcb` with controls `controls`,
    /// and loads back the state that VMLOAD moves from the VMCB at `host` at #VMEXIT. VMRUN saved
    /// the host's state `saved`, and `entered` tells whether its checks passed and the guest ran.
    SvmGuest { vmcb: PhysAddr, host: PhysAddr, saved: Saved, entered: bool, controls: SvmControls },
}

/// A logical processor's state, as far as the model tracks it.
pub ghost struct Processor {
    pub cr0: u64,
    pub cr2: u64,
    pub cr3: u64,
    pub cr4: u64,
    /// DR0 to DR3.
    pub dr: Seq<u64>,
    pub dr6: u64,
    pub dr7: u64,
    pub xcr0: u64,
    /// IA32_EFER, IA32_PAT, and VM_HSAVE_PA. The model tracks no other MSR, and a write to
    /// another one changes nothing that it tracks, but for one to the x2APIC ICR, which sends an
    /// IPI.
    pub efer: u64,
    pub pat: u64,
    pub hsave_pa: u64,
    pub gdtr: DescriptorTable,
    pub idtr: DescriptorTable,
    /// TR's selector.
    pub tr: u16,
    /// RFLAGS.IF.
    pub interrupts: bool,
    /// The global interrupt flag (APM §15.17).
    pub gif: bool,
    pub vmx: Option<VmxOperation>,
    /// The mappings that it caches for guests in VMX non-root operation, and for SVM guests.
    pub tlb: TlbState,
    pub svm_tlb: SvmTlbState,
    pub activity: Activity,
}

/// A VMCS (SDM Vol. 3C §27.1): its launch state, its fields by encoding, and the processor on
/// which it's active, if any. The processor keeps the data in the VMCS's region in a format of its
/// own, and may cache it, so the model keeps the fields apart from memory.
pub ghost struct Vmcs {
    pub launched: bool,
    pub fields: spec_fn(u32) -> u64,
    pub active: Option<CpuId>,
}

/// What the hardware uses a region of memory that it owns for, which decides how it may change
/// the region's contents.
pub ghost enum Purpose {
    /// Paging or EPT structures, whose entries' accessed and dirty flags the processor sets: bits
    /// 5 and 6, and bits 8 and 9 (SDM Vol. 3A §5.8; Vol. 3C §31.3).
    Table,
    /// Memory that the processor only reads: an MSR or I/O bitmap or permission map, an IDT, a
    /// TSS, or a host VMCB, for instance.
    Read,
    /// The AP trampoline's page, which the processor only reads, and only while it runs the
    /// trampoline (`Activity::Starting`), so that hv may take the page back between starts to
    /// write the next AP's parameters.
    Trampoline,
    /// A GDT, whose descriptors' accessed and busy flags the processor sets: bits 40 and 41.
    Descriptors,
    /// A VMXON region, a VMCS's region, a host save area, or a guest's VMCB, which the processor
    /// may write while it uses it as one.
    Vmxon,
    Vmcs,
    HostSave,
    Vmcb,
}

/// A region of memory that the hardware owns: its purpose, and its size in bytes.
pub ghost struct Region {
    pub purpose: Purpose,
    pub size: nat,
}

/// The root of a guest's translation of its physical addresses: an EPT, by its EPT pointer, or a
/// nested page table, by its nested CR3.
pub ghost enum Root {
    Ept(u64),
    Npt(u64),
}

/// Whom hv keeps a frame of memory for, as hv-spec's frame states say (`FrameState`): hv itself
/// (`Hv`, for hv's own frames and its pool's), the root partition (`Root`, for the root's frames
/// and those that hv reserves for it), or a child, whose guest-physical memory maps the frame,
/// by the root of the child's tables (`Shared`).
pub ghost enum FrameLabel {
    Hv,
    Root,
    Shared { child: Root },
}

/// hv's ghost labels on the hardware's memory, which no instruction reads or writes: the roots of
/// the tables that hv keeps for its guests (`roots`), those of its children's (`children`), the
/// frames that hold the tables' entries (`tables`), whom hv keeps each frame for (`frames`), the
/// frames of the MSR bitmaps and permission maps that keep its guests from writing the x2APIC ICR
/// (`filters`), the roots that each processor may be running a guest on, or about to, which hv
/// keeps as roots (`leased`), the pages that hv keeps as VMCBs of its guests, which hold no
/// table's or filter's frame (`vmcbs`), and the ASIDs that each processor is about to VMRUN with,
/// with the nested CR3s that it is to run them on, without flushing what it caches under them
/// (`committed`). The isolation theorems (`State::inv`) speak of them, and only hv's own steps
/// change them (`State::hv_store_step`), but for the leases and the commitments, which only the
/// processors that hold them change, and the VMCBs, which hv claims and ends the claims of
/// (`machine`).
pub ghost struct Labels {
    pub roots: Set<Root>,
    pub children: Set<Root>,
    pub tables: Set<FrameNumber>,
    pub frames: spec_fn(FrameNumber) -> FrameLabel,
    pub filters: Set<FrameNumber>,
    pub leased: Set<(Root, CpuId)>,
    pub vmcbs: Set<PhysAddr>,
    pub committed: Set<(CpuId, u32, u64)>,
}

/// The state of the hardware: its processors, the VMCSs by the physical addresses of their
/// regions, memory as the hardware reads it, the regions of memory that it owns by their physical
/// addresses, the capabilities of EPT and of nested paging, and hv's ghost labels on its memory.
///
/// The model leaves out the processors' own paging, apart from the tables that they own, and what
/// devices, DMA, and system-management mode do. Memory that the hardware doesn't own may change
/// at any step, since hv writes it without a transition, but for the frames of its guests' tables
/// and filters, which only hv's own steps change (`State::hv_store_step`).
pub ghost struct State {
    pub cpus: Map<CpuId, Processor>,
    pub vmcss: Map<PhysAddr, Vmcs>,
    pub mem: PhysMem,
    pub owned: Map<PhysAddr, Region>,
    pub ept_caps: EptCaps,
    pub npt_caps: NptCaps,
    pub labels: Labels,
}

/// The MSRs that the model tracks, and the x2APIC ICR (SDM Vol. 4 Table 2-2, APM §15.30.4).
pub const MSR_EFER: u32 = 0xc000_0080;

pub spec const MSR_PAT: u32 = 0x277;

pub const MSR_VM_HSAVE_PA: u32 = 0xc001_0117;

pub const MSR_X2APIC_ICR: u32 = 0x830;

/// IA32_EFER.LME and IA32_EFER.LMA, which only the processor writes (SDM Vol. 3A §2.2.1).
pub spec const EFER_LME: u64 = 0x100;

pub spec const EFER_LMA: u64 = 0x400;

/// The VMCS fields that the model reads, by encoding (SDM Vol. 3C Appendix B): the VM-execution,
/// VM-exit, and VM-entry controls; the VM-instruction error and the exit reason; and the
/// host-state fields that a VM exit loads.
pub spec const FIELD_VPID: u32 = 0x0000;

pub spec const FIELD_IO_BITMAP_A: u32 = 0x2000;

pub spec const FIELD_IO_BITMAP_B: u32 = 0x2002;

pub spec const FIELD_MSR_BITMAP: u32 = 0x2004;

pub spec const FIELD_EPTP: u32 = 0x201a;

pub spec const FIELD_TSC_MULTIPLIER: u32 = 0x2032;

pub spec const FIELD_PIN: u32 = 0x4000;

pub spec const FIELD_PROC: u32 = 0x4002;

pub spec const FIELD_CR3_TARGET_COUNT: u32 = 0x400a;

pub spec const FIELD_EXIT: u32 = 0x400c;

pub spec const FIELD_EXIT_MSR_STORE_COUNT: u32 = 0x400e;

pub spec const FIELD_EXIT_MSR_LOAD_COUNT: u32 = 0x4010;

pub spec const FIELD_ENTRY: u32 = 0x4012;

pub spec const FIELD_ENTRY_MSR_LOAD_COUNT: u32 = 0x4014;

pub spec const FIELD_ENTRY_INTERRUPTION: u32 = 0x4016;

pub spec const FIELD_ENTRY_ERROR_CODE: u32 = 0x4018;

pub spec const FIELD_ENTRY_INSTRUCTION_LENGTH: u32 = 0x401a;

pub spec const FIELD_PROC2: u32 = 0x401e;

pub spec const FIELD_INSTRUCTION_ERROR: u32 = 0x4400;

pub spec const FIELD_EXIT_REASON: u32 = 0x4402;

pub spec const FIELD_HOST_TR: u32 = 0x0c0c;

pub spec const FIELD_HOST_PAT: u32 = 0x2c00;

pub spec const FIELD_HOST_EFER: u32 = 0x2c02;

pub spec const FIELD_HOST_CR0: u32 = 0x6c00;

pub spec const FIELD_HOST_CR3: u32 = 0x6c02;

pub spec const FIELD_HOST_CR4: u32 = 0x6c04;

pub spec const FIELD_HOST_GDTR_BASE: u32 = 0x6c0c;

pub spec const FIELD_HOST_IDTR_BASE: u32 = 0x6c0e;

pub const FIELD_HOST_RSP: u32 = 0x6c14;

/// The CR0 bits that a VM exit loads from the host CR0 field: PG, AM, WP, NE, TS, EM, MP, and PE
/// (SDM Vol. 3C §30.5.1).
pub spec const EXIT_CR0_LOADED: u64 = 0x8005_002f;

/// The VMCB's control fields that the model reads, by offset (APM Appendix B): MSR_PROT is bit 60
/// of the word at 08h, the XSETBV intercept bit 13 of the word at 10h, the MSRPM's base at 48h,
/// the ASID and the TLB control at 58h, NP_ENABLE bit 0 at 90h, and N_CR3 at B0h. TR's selector
/// is in the state-save area at 490h.
pub spec const VMCB_INTERCEPTS: u64 = 0x08;

pub spec const VMCB_INTERCEPTS_2: u64 = 0x10;

pub spec const VMCB_MSRPM: u64 = 0x48;

pub spec const VMCB_GUEST: u64 = 0x58;

pub spec const VMCB_NESTED: u64 = 0x90;

pub spec const VMCB_NCR3: u64 = 0xb0;

pub spec const VMCB_TR: u64 = 0x490;

/// The part of a VMCB that VMSAVE writes: the state-save area, from 400h (APM §15.5.2).
pub spec const VMCB_SAVE: u64 = 0x400;

/// Where the AP trampoline's parameters (`ApParameters`) put what the model reads, in its page:
/// CR0, CR3, CR4, IA32_EFER, and the operands of LGDT and LIDT, which span the words at FE8h and
/// FF0h.
pub const AP_CR0: u64 = 0xfa8;

pub const AP_CR3: u64 = 0xfb0;

pub const AP_CR4: u64 = 0xfb8;

pub const AP_EFER: u64 = 0xfc0;

pub const AP_TABLES: u64 = 0xfe8;

pub const AP_IDTR_BASE: u64 = 0xff0;

/// The end of physical memory: MAXPHYADDR is at most 52 (SDM Vol. 3A §5.1.4).
pub spec const PHYS_END: int = 0x10_0000_0000_0000;

/// A page.
pub spec const PAGE: u64 = 0x1000;

/// The provenance of the permissions to physical memory, which name it by physical address.
pub uninterp spec fn physical() -> Provenance;

/// Whether `f` and `g`, a VMCS's fields, agree but for the fields `a` and `b`.
pub open spec fn agree_except(
    f: spec_fn(u32) -> u64,
    g: spec_fn(u32) -> u64,
    a: u32,
    b: u32,
) -> bool {
    forall|e: u32| e != a && e != b ==> #[trigger] g(e) == f(e)
}

/// The type of the VMCS field with encoding `e`: 0 for a control field, 1 for VM-exit
/// information, 2 for guest state, and 3 for host state (SDM Vol. 3C §27.11.2).
pub open spec fn field_type(e: u32) -> u32 {
    (e >> 10) & 3
}

/// The bits that a field with encoding `e` holds: 16, 64, 32, or, for a natural-width field, 64
/// (SDM Vol. 3C §27.11.2).
pub open spec fn field_mask(e: u32) -> u64 {
    match (e >> 13) & 3 {
        0 => 0xffff,
        2 => 0xffff_ffff,
        _ => 0xffff_ffff_ffff_ffff,
    }
}

/// Whether a VM exit took the fields of a VMCS from `f` to `g` (SDM Vol. 3C §30.2): it kept the
/// controls and the host state, but cleared the valid bit of the VM-entry interruption-information
/// field, unless bit 31 of the exit reason says that it ends a VM entry that failed, which leaves
/// the bit (§29.8), and may have stored the guest's IA32_EFER.LMA, which the model doesn't track,
/// in the "IA-32e mode guest" VM-entry control (bit 9), as a processor with IA32_VMX_MISC[5] does.
/// It may also have written the VM-exit information and the guest state.
pub open spec fn exit_fields(f: spec_fn(u32) -> u64, g: spec_fn(u32) -> u64) -> bool {
    &&& g(FIELD_ENTRY_INTERRUPTION) == if bit(g(FIELD_EXIT_REASON), 31) {
        f(FIELD_ENTRY_INTERRUPTION)
    } else {
        f(FIELD_ENTRY_INTERRUPTION) & 0x7fff_ffff
    }
    &&& g(FIELD_ENTRY) & !0x200u64 == f(FIELD_ENTRY) & !0x200u64
    &&& forall|e: u32|
        e != FIELD_ENTRY_INTERRUPTION && e != FIELD_ENTRY ==> {
            field_type(e) == 0 || field_type(e) == 3 ==> #[trigger] g(e) == f(e)
        }
}

/// The tags of the mappings that a guest with VM-execution controls `c` uses: its EPTP, and its
/// VPID, or 0 without "enable VPID" (SDM Vol. 3C §31.1).
pub open spec fn vmx_context(c: VmcsControls) -> TlbContext {
    TlbContext {
        eptp: c.eptp,
        vpid: if c.vpid_enabled() {
            c.vpid
        } else {
            0
        },
    }
}

/// The tags of the mappings that a guest with VMCB controls `c` uses.
pub open spec fn svm_context(c: SvmControls) -> SvmTlbContext {
    SvmTlbContext { asid: c.asid, ncr3: c.ncr3 }
}

/// The controls in the VMCB at `vmcb` in memory `mem`.
///
/// VMRUN may use copies of some controls that it cached at an earlier VMRUN of the same VMCB, for
/// those that the VMCB's clean bits mark unchanged (APM §15.15); the model takes them from
/// memory.
pub open spec fn svm_controls(mem: PhysMem, vmcb: PhysAddr) -> SvmControls {
    let guest = mem((vmcb + VMCB_GUEST) as u64);
    SvmControls {
        asid: (guest & 0xffff_ffff) as u32,
        tlb_control: ((guest >> 32) & 0xff) as u8,
        nested: bit(mem((vmcb + VMCB_NESTED) as u64), 0),
        ncr3: mem((vmcb + VMCB_NCR3) as u64),
        msr_prot: bit(mem((vmcb + VMCB_INTERCEPTS) as u64), 60),
        msrpm: map_base(mem((vmcb + VMCB_MSRPM) as u64)),
        xsetbv: bit(mem((vmcb + VMCB_INTERCEPTS_2) as u64), 13),
        intr: bit(mem((vmcb + VMCB_INTERCEPTS) as u64), 32),
        nmi: bit(mem((vmcb + VMCB_INTERCEPTS) as u64), 33),
    }
}

/// Whether a guest's WRMSR of `msr` exits under VMCB controls `c` and memory `mem` (APM §15.11).
pub open spec fn svm_msr_write_exits(mem: PhysMem, c: SvmControls, msr: u32) -> bool {
    c.msr_prot && match msrpm_range(msr) {
        Some(range) => map_bit(mem, c.msrpm, msrpm_bit(range, msr, true)),
        None => true,
    }
}

/// Processor `p` after a write of `value` to MSR `msr` other than the x2APIC ICR. IA32_EFER.LMA
/// keeps its value.
pub open spec fn msr_written(p: Processor, msr: u32, value: u64) -> Processor {
    if msr == MSR_EFER {
        Processor { efer: (value & !EFER_LMA) | (p.efer & EFER_LMA), ..p }
    } else if msr == MSR_PAT {
        Processor { pat: value, ..p }
    } else if msr == MSR_VM_HSAVE_PA {
        Processor { hsave_pa: value, ..p }
    } else {
        p
    }
}

/// IA32_EFER after a MOV to CR0 of `cr0` with IA32_EFER `efer`: LMA follows LME and the new PG
/// (SDM Vol. 3A §12.8.5).
pub open spec fn efer_after_cr0(efer: u64, cr0: u64) -> u64 {
    if efer & EFER_LME != 0 && bit(cr0, 31) {
        efer | EFER_LMA
    } else {
        efer & !EFER_LMA
    }
}

/// The host state that VMRUN saves from processor `p`.
pub open spec fn saved(p: Processor) -> Saved {
    Saved { cr0: p.cr0, cr3: p.cr3, cr4: p.cr4, efer: p.efer, gdtr: p.gdtr, idtr: p.idtr }
}

/// No labels.
pub open spec fn no_labels() -> Labels {
    Labels {
        roots: Set::empty(),
        children: Set::empty(),
        tables: Set::empty(),
        frames: |f: FrameNumber| FrameLabel::Hv,
        filters: Set::empty(),
        leased: Set::empty(),
        vmcbs: Set::empty(),
        committed: Set::empty(),
    }
}

/// No mappings.
pub open spec fn no_mappings() -> TlbState {
    TlbState { guest_phys: Set::empty(), combined: Set::empty() }
}

pub open spec fn no_svm_mappings() -> SvmTlbState {
    SvmTlbState { nested: Set::empty(), linear: Set::empty() }
}

/// Whether `q` is a processor after INIT: waiting for a start-up IPI outside VMX operation, with
/// GIF set and its TLBs invalidated (SDM Vol. 3A §12.1). The model leaves its registers unknown.
pub open spec fn initialized(q: Processor) -> bool {
    &&& q.activity is WaitForSipi
    &&& q.vmx is None
    &&& q.gif && !q.interrupts
    &&& q.tlb == no_mappings() && q.svm_tlb == no_svm_mappings()
}

/// Whether processor `p` may become `q` when it receives the IPI that a write of `icr` to the
/// x2APIC ICR sends (SDM Vol. 3A §13.6.1, §11.4.4): INIT resets a processor that doesn't run hv
/// or a guest, and a start-up IPI starts one that waits for it. INIT to a processor in VMX
/// operation stays pending, since VMX root operation blocks it, and a VM exit takes it from a
/// guest (SDM Vol. 3C §26.8, §28.2); to a processor that runs hv or a guest outside VMX
/// operation, as under SVM, where a clear GIF holds it pending (APM §15.17), the model lets it
/// reset the processor or leave it as it is. The model takes an IPI with a reserved delivery
/// mode as it takes INIT. Other IPIs change nothing that the model tracks.
pub open spec fn receives(p: Processor, q: Processor, icr: u64) -> bool {
    match icr_delivery_mode(icr) {
        Some(DeliveryMode::Init) | None => inits(p, q),
        Some(DeliveryMode::StartUp) => {
            let started = Processor {
                activity: Activity::Starting { vector: icr_vector(icr) as u8 },
                ..p
            };
            q == if p.activity is WaitForSipi {
                started
            } else {
                p
            }
        },
        Some(_) => q == p,
    }
}

/// Whether INIT may take processor `p` to `q` (`receives`).
pub open spec fn inits(p: Processor, q: Processor) -> bool {
    match p.activity {
        Activity::Firmware | Activity::WaitForSipi | Activity::Starting { .. } => initialized(q),
        _ => if p.vmx is Some {
            q == p
        } else {
            q == p || initialized(q)
        },
    }
}

/// Whether VMRUN of the VMCB at `vmcb`, with controls `controls`, may take processor `p` to `q`,
/// saving `p`'s host state, and entering the guest or, as `entered` tells, refusing to: the
/// trampoline's VMLOAD of the guest's state has set TR, and its STI RFLAGS.IF. The flushes by ASID
/// that TLB controls 03h and 07h ask for read as 00h, which allows any eviction.
pub open spec fn vmrun_takes(
    p: Processor,
    q: Processor,
    vmcb: PhysAddr,
    host: PhysAddr,
    controls: SvmControls,
    entered: bool,
) -> bool {
    let tlb_control = if controls.tlb_control <= 1 {
        controls.tlb_control
    } else {
        0
    };
    &&& q == Processor {
        tr: q.tr,
        gif: q.gif,
        interrupts: q.interrupts,
        svm_tlb: q.svm_tlb,
        activity: Activity::SvmGuest { vmcb, host, saved: saved(p), entered, controls },
        ..p
    }
    &&& vmrun_tlb(p.svm_tlb, q.svm_tlb, tlb_control, entered)
}

/// The 64-bit word at `offset` in the page at `page`.
pub open spec fn word(mem: PhysMem, page: PhysAddr, offset: u64) -> u64 {
    mem((page + offset) as u64)
}

/// Processor `p` once the AP trampoline in the page at `page`, with its parameters in `mem`, has
/// reached hv (`ap_trampoline!`): its LIDT and LGDT, in real mode, took 24-bit bases; its moves
/// to CR0, CR3, and CR4, in protected mode, took the low 32 bits of the parameters; and its write
/// to IA32_EFER took the parameter, before paging set LMA. It runs with interrupts disabled.
pub open spec fn ap_started(mem: PhysMem, page: PhysAddr, p: Processor) -> Processor {
    let tables = word(mem, page, AP_TABLES);
    let cr0 = cr0_after_mov(word(mem, page, AP_CR0) & 0xffff_ffff);
    Processor {
        cr0,
        cr3: word(mem, page, AP_CR3) & 0xffff_ffff,
        cr4: word(mem, page, AP_CR4) & 0xffff_ffff,
        efer: efer_after_cr0(word(mem, page, AP_EFER) & !EFER_LMA, cr0),
        gdtr: DescriptorTable { base: (tables >> 16) & 0xff_ffff, limit: (tables & 0xffff) as u16 },
        idtr: DescriptorTable {
            base: word(mem, page, AP_IDTR_BASE) & 0xff_ffff,
            limit: ((tables >> 48) & 0xffff) as u16,
        },
        interrupts: false,
        activity: Activity::Host,
        ..p
    }
}

impl Processor {
    /// The physical address of its VMXON region, in VMX operation.
    pub open spec fn vmxon_region(self) -> Option<PhysAddr> {
        match self.vmx {
            Some(op) => Some(op.vmxon),
            None => None,
        }
    }

    /// The physical address of its current VMCS, if it has one.
    pub open spec fn current_vmcs(self) -> Option<PhysAddr> {
        match self.vmx {
            Some(op) => op.current,
            None => None,
        }
    }

    /// The physical address of the VMCB of the SVM guest that it runs, if it runs one.
    pub open spec fn svm_vmcb(self) -> Option<PhysAddr> {
        match self.activity {
            Activity::SvmGuest { vmcb, .. } => Some(vmcb),
            _ => None,
        }
    }

    /// The physical address of the host VMCB of the SVM guest that it runs, from which the
    /// trampoline loads hv's state at the guest's #VMEXIT, if it runs one.
    pub open spec fn svm_host(self) -> Option<PhysAddr> {
        match self.activity {
            Activity::SvmGuest { host, .. } => Some(host),
            _ => None,
        }
    }

    /// The physical address of the AP trampoline's page, if it runs the trampoline.
    pub open spec fn trampoline_page(self) -> Option<PhysAddr> {
        match self.activity {
            Activity::Starting { vector } => Some((vector as u64 * PAGE) as u64),
            _ => None,
        }
    }

    /// Whether it runs an SVM guest with nested paging, whose paging registers, IA32_PAT among
    /// them, are the guest's own copies (APM §15.25.2).
    pub open spec fn svm_nested(self) -> bool {
        match self.activity {
            Activity::SvmGuest { controls, .. } => controls.nested,
            _ => false,
        }
    }
}

/// The VM-execution, VM-exit, and VM-entry controls in a VMCS's fields `f`.
pub open spec fn controls_of(f: spec_fn(u32) -> u64) -> VmcsControls {
    VmcsControls {
        pin: f(FIELD_PIN) as u32,
        proc1: f(FIELD_PROC) as u32,
        proc2: f(FIELD_PROC2) as u32,
        exit: f(FIELD_EXIT) as u32,
        entry: f(FIELD_ENTRY) as u32,
        cr3_target_count: f(FIELD_CR3_TARGET_COUNT) as u32,
        io_bitmap_a: f(FIELD_IO_BITMAP_A),
        io_bitmap_b: f(FIELD_IO_BITMAP_B),
        msr_bitmap: f(FIELD_MSR_BITMAP),
        vpid: f(FIELD_VPID) as u16,
        eptp: f(FIELD_EPTP),
        tsc_multiplier: f(FIELD_TSC_MULTIPLIER),
        exit_msr_store_count: f(FIELD_EXIT_MSR_STORE_COUNT) as u32,
        exit_msr_load_count: f(FIELD_EXIT_MSR_LOAD_COUNT) as u32,
        entry_msr_load_count: f(FIELD_ENTRY_MSR_LOAD_COUNT) as u32,
        event: f(FIELD_ENTRY_INTERRUPTION) as u32,
        event_error_code: f(FIELD_ENTRY_ERROR_CODE) as u32,
        entry_instruction_length: f(FIELD_ENTRY_INSTRUCTION_LENGTH) as u32,
    }
}

impl Vmcs {
    /// The VM-execution, VM-exit, and VM-entry controls in its fields.
    pub open spec fn controls(self) -> VmcsControls {
        controls_of(self.fields)
    }
}

impl State {
    /// Whether processor `c` runs hv, so that hv may take a step on it.
    pub open spec fn hosts(self, c: CpuId) -> bool {
        self.cpus.contains_key(c) && self.cpus[c].activity is Host
    }

    /// The state with processor `c` replaced by `p`.
    pub open spec fn with_cpu(self, c: CpuId, p: Processor) -> State {
        State { cpus: self.cpus.insert(c, p), ..self }
    }

    /// The state with the VMCS at `v` replaced by `vmcs`.
    pub open spec fn with_vmcs(self, v: PhysAddr, vmcs: Vmcs) -> State {
        State { vmcss: self.vmcss.insert(v, vmcs), ..self }
    }

    /// Whether the hardware uses the region that it owns at `base` as the structure that its
    /// purpose names, so that it may write the region, or, for the AP trampoline's page, read it.
    /// A VMCB is in use while an SVM guest runs on it, and while it's the host VMCB from which a
    /// guest's #VMEXIT is to load hv's state (`svm_exit`), so that hv neither takes it back
    /// (`reclaimable`) nor stores to it (`hv_may_store`) before then.
    pub open spec fn in_use(self, base: PhysAddr) -> bool {
        match self.owned[base].purpose {
            Purpose::Trampoline => exists|c: CpuId| #[trigger]
                self.cpus.contains_key(c) && self.cpus[c].trampoline_page() == Some(base),
            Purpose::Vmxon => exists|c: CpuId| #[trigger]
                self.cpus.contains_key(c) && self.cpus[c].vmxon_region() == Some(base),
            Purpose::Vmcs => self.vmcss.contains_key(base) && self.vmcss[base].active is Some,
            Purpose::HostSave => exists|c: CpuId| #[trigger]
                self.cpus.contains_key(c) && self.cpus[c].hsave_pa == base,
            Purpose::Vmcb => exists|c: CpuId| #[trigger]
                self.cpus.contains_key(c) && (self.cpus[c].svm_vmcb() == Some(base)
                    || self.cpus[c].svm_host() == Some(base)),
            _ => false,
        }
    }

    /// Whether the hardware may change the word at `a` from its value in this state to its value
    /// in `post`, in the region that it owns at `base`: set accessed and dirty flags in a table,
    /// or accessed and busy flags in a GDT, or anything in a structure that it uses in either
    /// state.
    pub open spec fn region_allows(self, post: State, base: PhysAddr, a: PhysAddr) -> bool {
        let (v, w) = ((self.mem)(a), (post.mem)(a));
        match self.owned[base].purpose {
            Purpose::Table => w == v | (w & 0x360),
            Purpose::Read | Purpose::Trampoline => false,
            Purpose::Descriptors => w == v | (w & 0x300_0000_0000),
            _ => self.in_use(base) || post.in_use(base),
        }
    }

    /// Whether processor `c` runs a guest that may write `v` to the word at `a`: in VMX non-root
    /// operation, through its EPT mappings, or anywhere with controls outside the EPT model; under
    /// SVM, through its nested mappings, by a nested walk, or anywhere without nested paging.
    pub open spec fn guest_writes(self, c: CpuId, a: PhysAddr, v: u64) -> bool {
        let p = self.cpus[c];
        match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(vmcs) => {
                    let controls = self.vmcss[vmcs].controls();
                    ||| !controls_modeled(controls)
                    ||| may_access(
                        self.mem,
                        self.ept_caps,
                        p.tlb,
                        vmx_context(controls),
                        a,
                        AccessKind::Write,
                    )
                },
                None => true,
            },
            Activity::SvmGuest { entered, controls, .. } => entered && {
                let ctx = svm_context(controls);
                ||| !controls.nested || controls.asid == 0
                ||| svm_may_access(self.mem, self.npt_caps, p.svm_tlb, ctx, a, AccessKind::Write)
                ||| npt_walk_may_write(self.mem, self.npt_caps, p.svm_tlb.nested, ctx, a, v)
            },
            _ => false,
        }
    }

    /// Whether the word at `a` may take its value in `post`: each region that the hardware owns
    /// and that holds it allows the change, but in a frame of hv's guests' tables or filters
    /// (`Labels`), which only hv's own steps change (`hv_store_step`); or a guest may write it.
    pub open spec fn may_change(self, post: State, a: PhysAddr) -> bool {
        ||| !self.labels.tables.contains(frame_number(a)) && !self.labels.filters.contains(
            frame_number(a),
        ) && forall|base: PhysAddr| #[trigger]
            self.owned.contains_key(base) && base <= a < base + self.owned[base].size
                ==> self.region_allows(post, base, a)
        ||| exists|c: CpuId| #[trigger]
            self.cpus.contains_key(c) && self.guest_writes(c, a, (post.mem)(a))
    }

    /// Whether memory changed only where `extra` allows it, or the hardware or a guest may change
    /// it.
    pub open spec fn mem_changes(self, post: State, extra: spec_fn(PhysAddr) -> bool) -> bool {
        forall|a: PhysAddr| #[trigger]
            (post.mem)(a) != (self.mem)(a) ==> extra(a) || self.may_change(post, a)
    }

    /// Whether processor `c` may take the guest mappings of `q`: it evicts mappings, or, running a
    /// guest, caches more from the guest's tables.
    pub open spec fn caches(self, c: CpuId, q: Processor) -> bool {
        let p = self.cpus[c];
        &&& q == Processor { tlb: q.tlb, svm_tlb: q.svm_tlb, ..p }
        &&& {
            ||| tlb_evicts(p.tlb, q.tlb)
            ||| p.activity is Guest && match p.current_vmcs() {
                Some(v) => tlb_fill(
                    self.mem,
                    self.ept_caps,
                    vmx_context(self.vmcss[v].controls()),
                    p.tlb,
                    q.tlb,
                ),
                None => false,
            }
        }
        &&& {
            ||| svm_tlb_evicts(p.svm_tlb, q.svm_tlb)
            ||| match p.activity {
                Activity::SvmGuest { entered, controls, .. } => entered && svm_tlb_fill(
                    self.mem,
                    self.npt_caps,
                    svm_context(controls),
                    p.svm_tlb,
                    q.svm_tlb,
                ),
                _ => false,
            }
        }
    }

    /// A step of hv's on processor `c` that changes nothing that the model tracks: a read of a
    /// register, an MSR, or a port, a write to a port, HLT, or WBINVD, for instance.
    pub open spec fn unchanged(self, post: State, c: CpuId) -> bool {
        self.hosts(c) && post == self
    }

    /// hv's step on processor `c` that leaves it as `q` and changes nothing else.
    pub open spec fn sets(self, post: State, c: CpuId, q: Processor) -> bool {
        self.hosts(c) && post == self.with_cpu(c, q)
    }

    /// MOV to CR0 of `value` (`write_cr0`).
    pub open spec fn write_cr0(self, post: State, c: CpuId, value: u64) -> bool {
        let p = self.cpus[c];
        self.sets(
            post,
            c,
            Processor { cr0: cr0_after_mov(value), efer: efer_after_cr0(p.efer, value), ..p },
        )
    }

    /// MOV to CR2 of `value` (`write_cr2`).
    pub open spec fn write_cr2(self, post: State, c: CpuId, value: u64) -> bool {
        self.sets(post, c, Processor { cr2: value, ..self.cpus[c] })
    }

    /// MOV to CR3 of `value` (`write_cr3`): with CR4.PCIDE, bit 63 only decides whether the
    /// processor keeps its mappings (SDM Vol. 3A §5.10.4.1).
    pub open spec fn write_cr3(self, post: State, c: CpuId, value: u64) -> bool {
        let p = self.cpus[c];
        let cr3 = if bit(p.cr4, 17) {
            value & 0x7fff_ffff_ffff_ffff
        } else {
            value
        };
        self.sets(post, c, Processor { cr3, ..p })
    }

    /// MOV to CR4 of `value` (`write_cr4`).
    pub open spec fn write_cr4(self, post: State, c: CpuId, value: u64) -> bool {
        self.sets(post, c, Processor { cr4: value, ..self.cpus[c] })
    }

    /// MOV to DR`n` of `value`, for `n` from 0 to 3 (`write_dr`).
    pub open spec fn write_dr(self, post: State, c: CpuId, n: u8, value: u64) -> bool {
        let p = self.cpus[c];
        n < 4 && self.sets(post, c, Processor { dr: p.dr.update(n as int, value), ..p })
    }

    /// MOV to DR6 of `value` (`write_dr6`): DR6 holds what's written in the bits that every
    /// processor keeps ([`DR6_HELD`]), and the model leaves the others open: the processor fixes
    /// them, or with some features keeps some of them.
    pub open spec fn write_dr6(self, post: State, c: CpuId, value: u64) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        &&& q.dr6 & DR6_HELD == value & DR6_HELD
        &&& self.sets(post, c, Processor { dr6: q.dr6, ..p })
    }

    /// MOV to DR7 of `value` (`write_dr7`): DR7 holds what's written in the bits that every
    /// processor keeps ([`DR7_HELD`]), and the model leaves the others open, as for DR6.
    pub open spec fn write_dr7(self, post: State, c: CpuId, value: u64) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        &&& q.dr7 & DR7_HELD == value & DR7_HELD
        &&& self.sets(post, c, Processor { dr7: q.dr7, ..p })
    }

    /// The general-detect #DB that a MOV to or from a debug register on processor `c` raises
    /// before it executes, while DR7.GD is set (SDM Vol. 3B §20.2.4), with hv's #DB handler, which
    /// resumes the MOV (`exception::general_detect` in hv): delivering the #DB sets DR6.BD and
    /// clears GD, so that the handler and then the MOV can access the debug registers, and the
    /// handler resets DR6. hv sets GD only to test its handler (`general_detect_write_dr0`,
    /// `general_detect_read_dr0`), but a guest's GD survives #VMEXIT (`svm_exit`).
    pub open spec fn general_detect(self, post: State, c: CpuId) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        &&& p.dr7 & DR7_GD != 0
        &&& self.sets(post, c, Processor { dr6: q.dr6, dr7: p.dr7 & !DR7_GD, ..p })
    }

    /// XSETBV of `value` to XCR0 (`xsetbv`).
    pub open spec fn xsetbv(self, post: State, c: CpuId, value: u64) -> bool {
        self.sets(post, c, Processor { xcr0: value, ..self.cpus[c] })
    }

    /// LGDT of a table at `base` with limit `limit` (`load_gdt`).
    pub open spec fn load_gdt(self, post: State, c: CpuId, base: u64, limit: u16) -> bool {
        self.sets(post, c, Processor { gdtr: DescriptorTable { base, limit }, ..self.cpus[c] })
    }

    /// LIDT of a table at `base` with limit `limit` (`load_idt`).
    pub open spec fn load_idt(self, post: State, c: CpuId, base: u64, limit: u16) -> bool {
        self.sets(post, c, Processor { idtr: DescriptorTable { base, limit }, ..self.cpus[c] })
    }

    /// LTR of `selector` (`load_tr`). The busy flag that it sets in the GDT is a change that the
    /// environment may make to a GDT that the hardware owns at any step.
    pub open spec fn load_tr(self, post: State, c: CpuId, selector: u16) -> bool {
        self.sets(post, c, Processor { tr: selector, ..self.cpus[c] })
    }

    /// Whether the processors after `post` are those of this state after `sender` sends the IPI of
    /// a write of `icr` to the x2APIC ICR, and nothing else changed.
    pub open spec fn sends(self, post: State, sender: CpuId, icr: u64) -> bool {
        &&& post == State { cpus: post.cpus, ..self }
        &&& post.cpus.dom() == self.cpus.dom()
        &&& forall|t: CpuId| #[trigger]
            self.cpus.contains_key(t) ==> if ipi_addresses(sender, icr, t) {
                receives(self.cpus[t], post.cpus[t], icr)
            } else {
                post.cpus[t] == self.cpus[t]
            }
    }

    /// WRMSR of `value` to `msr` (`write_msr`).
    pub open spec fn write_msr(self, post: State, c: CpuId, msr: u32, value: u64) -> bool {
        &&& self.hosts(c)
        &&& if msr == MSR_X2APIC_ICR {
            self.sends(post, c, value)
        } else {
            post == self.with_cpu(c, msr_written(self.cpus[c], msr, value))
        }
    }

    /// WRMSR of `value` to `msr` that may fault, with `ok` false if it did (`try_write_msr`).
    pub open spec fn try_write_msr(
        self,
        post: State,
        c: CpuId,
        msr: u32,
        value: u64,
        ok: bool,
    ) -> bool {
        if ok {
            self.write_msr(post, c, msr, value)
        } else {
            self.unchanged(post, c)
        }
    }

    /// A VMX instruction on processor `c` that failed with `fail`: VMfailInvalid changes nothing,
    /// and VMfailValid writes the VM-instruction error field of the current VMCS (SDM Vol. 3C
    /// §33.2).
    pub open spec fn vm_failed(self, post: State, c: CpuId, fail: VmFail) -> bool {
        &&& self.hosts(c)
        &&& match fail {
            VmFail::Invalid => post == self,
            VmFail::Valid => match self.cpus[c].current_vmcs() {
                Some(v) => {
                    let vmcs = self.vmcss[v];
                    &&& self.vmcss.contains_key(v)
                    &&& post == self.with_vmcs(v, Vmcs { fields: post.vmcss[v].fields, ..vmcs })
                    &&& agree_except(
                        vmcs.fields,
                        post.vmcss[v].fields,
                        FIELD_INSTRUCTION_ERROR,
                        FIELD_INSTRUCTION_ERROR,
                    )
                },
                None => false,
            },
        }
    }

    /// VMXON with the region at `region`, with outcome `r` (`vmxon`).
    pub open spec fn vmxon(
        self,
        post: State,
        c: CpuId,
        region: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => {
                let p = self.cpus[c];
                &&& p.vmx is None
                &&& self.sets(
                    post,
                    c,
                    Processor { vmx: Some(VmxOperation { vmxon: region, current: None }), ..p },
                )
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// VMXOFF, with outcome `r` (`vmxoff`). The VMCSs that were active on the processor are left
    /// inactive, with unknown contents, and the processor may write their regions.
    pub open spec fn vmxoff(self, post: State, c: CpuId, r: Result<(), VmFail>) -> bool {
        match r {
            Ok(()) => {
                let p = self.cpus[c];
                &&& p.vmx is Some
                &&& self.hosts(c)
                &&& post == State {
                    vmcss: post.vmcss,
                    mem: post.mem,
                    ..self.with_cpu(c, Processor { vmx: None, ..p })
                }
                &&& post.vmcss.dom() == self.vmcss.dom()
                &&& forall|v: PhysAddr| #[trigger]
                    self.vmcss.contains_key(v) ==> if self.vmcss[v].active == Some(c) {
                        post.vmcss[v].active is None
                    } else {
                        post.vmcss[v] == self.vmcss[v]
                    }
                &&& self.mem_changes(post, |a: PhysAddr| false)
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// VMCLEAR of the VMCS at `v`, with outcome `r` (`vmclear`): it becomes a VMCS that's clear and
    /// inactive, and not current; a region that wasn't a VMCS takes unknown fields. The processor
    /// writes the region. The model leaves open what clearing a VMCS that's active on another
    /// processor does.
    pub open spec fn vmclear(
        self,
        post: State,
        c: CpuId,
        v: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => match self.cpus[c].vmx {
                Some(op) => {
                    let fields = if self.vmcss.contains_key(v) {
                        self.vmcss[v].fields
                    } else {
                        post.vmcss[v].fields
                    };
                    let current = if op.current == Some(v) {
                        None
                    } else {
                        op.current
                    };
                    let q = Processor { vmx: Some(VmxOperation { current, ..op }), ..self.cpus[c] };
                    &&& self.hosts(c)
                    &&& {
                        ||| self.vmcss.contains_key(v) && self.vmcss[v].active is Some
                            && self.vmcss[v].active != Some(c)
                        ||| {
                            &&& post == State {
                                mem: post.mem,
                                ..self.with_cpu(c, q).with_vmcs(
                                    v,
                                    Vmcs { launched: false, fields, active: None },
                                )
                            }
                            &&& self.mem_changes(post, |a: PhysAddr| v <= a < v + PAGE)
                        }
                    }
                },
                None => false,
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// VMPTRLD of the VMCS at `v`, with outcome `r` (`vmptrld`): it becomes active on the
    /// processor, and current. A region that VMCLEAR didn't initialize takes unknown contents, and
    /// the model leaves open what loading a VMCS that's active on another processor does.
    pub open spec fn vmptrld(
        self,
        post: State,
        c: CpuId,
        v: PhysAddr,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => match self.cpus[c].vmx {
                Some(op) => {
                    let vmcs = if self.vmcss.contains_key(v) {
                        Vmcs { active: Some(c), ..self.vmcss[v] }
                    } else {
                        Vmcs { active: Some(c), ..post.vmcss[v] }
                    };
                    let q = Processor {
                        vmx: Some(VmxOperation { current: Some(v), ..op }),
                        ..self.cpus[c]
                    };
                    &&& self.hosts(c)
                    &&& {
                        ||| self.vmcss.contains_key(v) && self.vmcss[v].active is Some
                            && self.vmcss[v].active != Some(c)
                        ||| post == self.with_cpu(c, q).with_vmcs(v, vmcs)
                    }
                },
                None => false,
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// VMREAD, with outcome `r` (`vmread`).
    pub open spec fn vmread(self, post: State, c: CpuId, r: Result<u64, VmFail>) -> bool {
        match r {
            Ok(_) => self.unchanged(post, c),
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// VMWRITE of `value` to the field with encoding `field` of the current VMCS, with outcome `r`
    /// (`vmwrite`): the field takes the bits of `value` that it holds. The model leaves open what
    /// a write to the high half of a 64-bit field does to the field.
    pub open spec fn vmwrite(
        self,
        post: State,
        c: CpuId,
        field: u32,
        value: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => match self.cpus[c].current_vmcs() {
                Some(v) => {
                    let vmcs = self.vmcss[v];
                    let g = post.vmcss[v].fields;
                    &&& self.hosts(c)
                    &&& self.vmcss.contains_key(v)
                    &&& post == self.with_vmcs(v, Vmcs { fields: g, ..vmcs })
                    &&& if field & 1 == 0 {
                        &&& g(field) == value & field_mask(field)
                        &&& agree_except(vmcs.fields, g, field, field)
                    } else {
                        agree_except(vmcs.fields, g, field, field & !1u32)
                    }
                },
                None => false,
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// INVEPT of type `kind`, with outcome `r` (`invept`).
    pub open spec fn invept(
        self,
        post: State,
        c: CpuId,
        kind: InveptType,
        eptp: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => {
                let (p, q) = (self.cpus[c], post.cpus[c]);
                let kind = match kind {
                    InveptType::SingleContext => tlb::InveptType::SingleContext,
                    InveptType::AllContext => tlb::InveptType::AllContext,
                };
                &&& self.sets(post, c, Processor { tlb: q.tlb, ..p })
                &&& tlb::invept(p.tlb, q.tlb, kind, eptp)
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// INVVPID of type `kind`, with outcome `r` (`invvpid`).
    pub open spec fn invvpid(
        self,
        post: State,
        c: CpuId,
        kind: InvvpidType,
        vpid: u16,
        addr: u64,
        r: Result<(), VmFail>,
    ) -> bool {
        match r {
            Ok(()) => {
                let (p, q) = (self.cpus[c], post.cpus[c]);
                let kind = match kind {
                    InvvpidType::IndividualAddress => tlb::InvvpidType::IndividualAddress,
                    InvvpidType::SingleContext => tlb::InvvpidType::SingleContext,
                    InvvpidType::AllContext => tlb::InvvpidType::AllContext,
                    InvvpidType::SingleContextRetainingGlobals => {
                        tlb::InvvpidType::SingleContextRetainingGlobals
                    },
                };
                &&& self.sets(post, c, Processor { tlb: q.tlb, ..p })
                &&& tlb::invvpid(p.tlb, q.tlb, kind, vpid, addr)
            },
            Err(fail) => self.vm_failed(post, c, fail),
        }
    }

    /// A VM entry through `vm_enter`, VMLAUNCH or with `resume` VMRESUME, with outcome `outcome`
    /// (`vmlaunch`, `vmresume`). The trampoline first writes the host RSP field, and may write
    /// IA32_SPEC_CTRL and IA32_FLUSH_CMD, which the model doesn't track. A VM entry runs the
    /// current VMCS's guest until a VM exit (`vmx_exit`), which a VM entry that fails its checks
    /// on the guest state makes at once; the model leaves open whether such a VM entry launches
    /// the VMCS.
    pub open spec fn vm_entry(
        self,
        post: State,
        c: CpuId,
        resume: bool,
        outcome: Result<VmxEntry, VmFail>,
    ) -> bool {
        match self.cpus[c].current_vmcs() {
            Some(v) => {
                let vmcs = self.vmcss[v];
                let (p, q, g) = (self.cpus[c], post.cpus[c], post.vmcss[v].fields);
                &&& self.hosts(c)
                &&& self.vmcss.contains_key(v)
                &&& match outcome {
                    Ok(VmxEntry::Exited) => {
                        let launched = post.vmcss[v].launched;
                        &&& resume == vmcs.launched
                        &&& vmcs.launched ==> launched
                        &&& post == self.with_cpu(
                            c,
                            Processor { activity: Activity::Guest, tlb: q.tlb, ..p },
                        ).with_vmcs(v, Vmcs { launched, fields: g, ..vmcs })
                        &&& agree_except(vmcs.fields, g, FIELD_HOST_RSP, FIELD_HOST_RSP)
                        &&& vmx_transition(p.tlb, q.tlb, vmcs.controls().vpid_enabled())
                    },
                    Err(VmFail::Valid) => {
                        &&& post == self.with_vmcs(v, Vmcs { fields: g, ..vmcs })
                        &&& agree_except(vmcs.fields, g, FIELD_HOST_RSP, FIELD_INSTRUCTION_ERROR)
                    },
                    _ => {
                        &&& post == self.with_vmcs(v, Vmcs { fields: g, ..vmcs })
                        &&& agree_except(vmcs.fields, g, FIELD_HOST_RSP, FIELD_HOST_RSP)
                    },
                }
            },
            None => self.hosts(c) && outcome == Err::<VmxEntry, VmFail>(VmFail::Invalid) && post
                == self,
        }
    }

    /// A VM exit on processor `c`, back to hv through `vm_exit` (SDM Vol. 3C §30.5): the
    /// processor loads its host state from the current VMCS, and the guest may have left CR2, DR0
    /// to DR3, and DR6 changed, and IA32_EFER and IA32_PAT, unless the VMCS loads them, with
    /// controls within the model, which use no MSR-load list. The VM exit writes the VMCS's
    /// VM-exit information, its guest state, and two VM-entry controls (`exit_fields`), and the
    /// trampoline writes IA32_SPEC_CTRL, which the model doesn't track.
    pub open spec fn vmx_exit(self, post: State, c: CpuId) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        &&& self.cpus.contains_key(c)
        &&& p.activity is Guest
        &&& match p.current_vmcs() {
            Some(v) => {
                let vmcs = self.vmcss[v];
                let (f, g) = (vmcs.fields, post.vmcss[v].fields);
                let controls = vmcs.controls();
                &&& self.vmcss.contains_key(v)
                &&& post == State {
                    mem: post.mem,
                    ..self.with_cpu(c, q).with_vmcs(v, Vmcs { fields: g, ..vmcs })
                }
                &&& exit_fields(f, g)
                &&& q == Processor {
                    cr0: q.cr0,
                    cr2: q.cr2,
                    cr3: f(FIELD_HOST_CR3),
                    cr4: f(FIELD_HOST_CR4),
                    dr: q.dr,
                    dr6: q.dr6,
                    dr7: 0x400,
                    efer: q.efer,
                    pat: q.pat,
                    gdtr: DescriptorTable { base: f(FIELD_HOST_GDTR_BASE), limit: 0xffff },
                    idtr: DescriptorTable { base: f(FIELD_HOST_IDTR_BASE), limit: 0xffff },
                    tr: f(FIELD_HOST_TR) as u16,
                    interrupts: false,
                    tlb: q.tlb,
                    activity: Activity::Host,
                    ..p
                }
                &&& q.cr0 & EXIT_CR0_LOADED == f(FIELD_HOST_CR0) & EXIT_CR0_LOADED
                &&& q.dr.len() == p.dr.len()
                &&& controls_modeled(controls) && controls.exit_load_efer() ==> q.efer == f(
                    FIELD_HOST_EFER,
                )
                &&& controls_modeled(controls) && controls.exit_load_pat() ==> q.pat == f(
                    FIELD_HOST_PAT,
                )
                &&& vmx_transition(p.tlb, q.tlb, controls.vpid_enabled())
                &&& self.mem_changes(post, |a: PhysAddr| false)
            },
            None => false,
        }
    }

    /// A VMRUN through `svm_enter` of the VMCB at `vmcb`, with the host's VMLOAD state in the VMCB
    /// at `host`, and with outcome `outcome` (`vmrun_guest`). The trampoline clears GIF, and sets it
    /// again if a gate keeps it from entering. Otherwise it may send an NMI and write
    /// IA32_SPEC_CTRL and IA32_DEBUGCTL, which change nothing that the model tracks, loads the
    /// guest's VMLOAD state, and sets RFLAGS.IF; then VMRUN saves the host's state in the host
    /// save area, may write the VMCB, and, if its checks pass, flushes the mappings that the TLB
    /// control asks for and runs the guest, until a #VMEXIT (`svm_exit`).
    pub open spec fn svm_entry(
        self,
        post: State,
        c: CpuId,
        vmcb: PhysAddr,
        host: PhysAddr,
        outcome: SvmEntry,
    ) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        let controls = svm_controls(self.mem, vmcb);
        &&& self.hosts(c)
        &&& match outcome {
            SvmEntry::Gated => post == self.with_cpu(c, Processor { gif: true, ..p }),
            SvmEntry::Exited => {
                &&& post == State { mem: post.mem, ..self.with_cpu(c, q) }
                &&& vmrun_takes(p, q, vmcb, host, controls, true) || vmrun_takes(
                    p,
                    q,
                    vmcb,
                    host,
                    controls,
                    false,
                )
                &&& self.mem_changes(
                    post,
                    |a: PhysAddr| p.hsave_pa <= a < p.hsave_pa + PAGE || vmcb <= a < vmcb + PAGE,
                )
            },
        }
    }

    /// A #VMEXIT on processor `c`, back to hv through `svm_enter` (APM §15.6): the processor loads
    /// the host state that VMRUN saved and writes the VMCB, the trampoline saves the guest's
    /// VMLOAD state in the VMCB and loads the host's, which sets TR, clears RFLAGS.IF, and sets
    /// GIF. The guest may have left CR2, the debug registers, DR7.GD included (`general_detect`),
    /// and, unless XSETBV is intercepted, XCR0 changed. IA32_PAT stays as it is: the guest's if it
    /// wrote it without nested paging, and otherwise the host's (`guest_msr_write`).
    pub open spec fn svm_exit(self, post: State, c: CpuId) -> bool {
        let (p, q) = (self.cpus[c], post.cpus[c]);
        &&& self.cpus.contains_key(c)
        &&& match p.activity {
            Activity::SvmGuest { vmcb, host, saved, controls, .. } => {
                &&& post == State { mem: post.mem, ..self.with_cpu(c, q) }
                &&& q == Processor {
                    cr0: saved.cr0,
                    cr2: q.cr2,
                    cr3: saved.cr3,
                    cr4: saved.cr4,
                    dr: q.dr,
                    dr6: q.dr6,
                    dr7: q.dr7,
                    xcr0: if controls.xsetbv {
                        p.xcr0
                    } else {
                        q.xcr0
                    },
                    efer: saved.efer,
                    gdtr: saved.gdtr,
                    idtr: saved.idtr,
                    tr: (word(self.mem, host, VMCB_TR) & 0xffff) as u16,
                    interrupts: false,
                    gif: true,
                    activity: Activity::Host,
                    ..p
                }
                &&& q.dr.len() == p.dr.len()
                &&& self.mem_changes(post, |a: PhysAddr| vmcb <= a < vmcb + PAGE)
            },
            _ => false,
        }
    }

    /// VMSAVE to the VMCB at `vmcb` (`vmsave`), which writes its state-save area.
    pub open spec fn vmsave(self, post: State, c: CpuId, vmcb: PhysAddr) -> bool {
        &&& self.hosts(c)
        &&& post == State { mem: post.mem, ..self }
        &&& self.mem_changes(post, |a: PhysAddr| vmcb + VMCB_SAVE <= a < vmcb + PAGE)
    }

    /// CLGI (`clgi`).
    pub open spec fn clgi(self, post: State, c: CpuId) -> bool {
        self.sets(post, c, Processor { gif: false, ..self.cpus[c] })
    }

    /// Whether processor `c` runs a guest whose WRMSR of `msr` doesn't exit.
    pub open spec fn guest_writes_msr(self, c: CpuId, msr: u32) -> bool {
        let p = self.cpus[c];
        match p.activity {
            Activity::Guest => match p.current_vmcs() {
                Some(v) => !msr_access_exits(self.mem, self.vmcss[v].controls(), msr, true),
                None => true,
            },
            Activity::SvmGuest { entered, controls, .. } => entered && !svm_msr_write_exits(
                self.mem,
                controls,
                msr,
            ),
            _ => false,
        }
    }

    /// A guest's WRMSR of `value` to `msr` on processor `c` that doesn't exit, which changes the
    /// processor's MSRs as hv's would, until a VM exit or #VMEXIT loads them, and sends the IPI of
    /// a write to the x2APIC ICR. Under nested paging, an SVM guest writes IA32_PAT's guest copy,
    /// G_PAT, which #VMEXIT writes to the VMCB, and the host's PAT keeps its value (APM §15.25.2,
    /// §15.25.4).
    pub open spec fn guest_msr_write(self, post: State, c: CpuId, msr: u32, value: u64) -> bool {
        &&& self.cpus.contains_key(c)
        &&& self.guest_writes_msr(c, msr)
        &&& if msr == MSR_X2APIC_ICR {
            self.sends(post, c, value)
        } else if msr == MSR_PAT && self.cpus[c].svm_nested() {
            post == self
        } else {
            post == self.with_cpu(c, msr_written(self.cpus[c], msr, value))
        }
    }

    /// The AP trampoline on processor `c` reaching hv (`ap_trampoline!`, `ap_started`).
    pub open spec fn ap_start(self, post: State, c: CpuId) -> bool {
        let p = self.cpus[c];
        &&& self.cpus.contains_key(c)
        &&& match p.activity {
            Activity::Starting { vector } => post == self.with_cpu(
                c,
                ap_started(self.mem, (vector as u64 * PAGE) as u64, p),
            ),
            _ => false,
        }
    }

    /// The hardware's own changes to memory and to the processors' guest mappings, which it may
    /// make at any step (`mem_changes`, `caches`).
    pub open spec fn background(self, post: State) -> bool {
        &&& post == State { cpus: post.cpus, mem: post.mem, ..self }
        &&& post.cpus.dom() == self.cpus.dom()
        &&& forall|c: CpuId| #[trigger] self.cpus.contains_key(c) ==> self.caches(c, post.cpus[c])
        &&& self.mem_changes(post, |a: PhysAddr| false)
    }

    /// Whether hv may store to the word at `a` without the token (`hv_store_step`): the hardware
    /// owns no region that holds it, but VMCBs that no processor uses.
    pub open spec fn hv_may_store(self, a: PhysAddr) -> bool {
        forall|base: PhysAddr| #[trigger]
            self.owned.contains_key(base) && base <= a < base + self.owned[base].size ==> {
                &&& self.owned[base].purpose == Purpose::Vmcb
                &&& !self.in_use(base)
            }
    }

    /// Whether hv's steps without the token may take processor `p` to `q` (`hv_reg_step`): they
    /// change its registers, but not its VMX operation, what it runs, or its guest mappings, or
    /// the IPIs that hv sends reach it (`receives`).
    pub open spec fn hv_keeps(p: Processor, q: Processor) -> bool {
        ||| {
            &&& q.vmx == p.vmx
            &&& q.activity == p.activity
            &&& q.tlb == p.tlb
            &&& q.svm_tlb == p.svm_tlb
        }
        ||| exists|icr: u64| #[trigger] receives(p, q, icr)
    }

    /// Steps of hv's that the model doesn't take through the token, on any processor: writes to
    /// its registers and MSRs and the IPIs that it sends (`hv_reg_step`), and its stores to memory
    /// and changes to its labels (`hv_store_step`). A step that does both is a store step followed
    /// by a register step.
    pub open spec fn hv_step(self, post: State) -> bool {
        ||| self.hv_reg_step(post)
        ||| self.hv_store_step(post)
    }

    /// hv's writes to its processors' registers and MSRs, and the IPIs that it sends, without the
    /// token: each processor changes as `hv_keeps` says, and nothing else changes. These steps
    /// keep `safe` (`isolation::proofs::lemma_hv_reg_step`), and each transition that models a
    /// wrapper that doesn't take the token is one (`proofs::lemma_register_steps`).
    pub open spec fn hv_reg_step(self, post: State) -> bool {
        &&& post == State { cpus: post.cpus, ..self }
        &&& post.cpus.dom() == self.cpus.dom()
        &&& forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) ==> State::hv_keeps(self.cpus[c], post.cpus[c])
    }

    /// hv's stores without the token to memory that the hardware doesn't own (`hv_may_store`),
    /// edits of its guests' tables among them, and its changes to its labels (`Labels`), but the
    /// roots that it leases, its VMCBs, and the ASIDs that it commits processors to. Nothing else
    /// changes.
    ///
    /// The model takes it that these steps keep `safe`, which hv's code doesn't show yet: it's a
    /// premise of the isolation theorems (docs/TRUSTED.md, "hv's steps without the hardware's
    /// token"). Among other things, hv changes whom it keeps a frame for (`Labels`) only once no
    /// processor may still reach the frame through what it caches for a guest that may no longer
    /// reach it, and it keeps each filter that a guest runs with intercepting the guest's writes of
    /// the x2APIC ICR.
    pub open spec fn hv_store_step(self, post: State) -> bool {
        &&& post == State { mem: post.mem, labels: post.labels, ..self }
        &&& post.labels.leased == self.labels.leased
        &&& post.labels.vmcbs == self.labels.vmcbs
        &&& post.labels.committed == self.labels.committed
        &&& forall|a: PhysAddr| #[trigger] (post.mem)(a) != (self.mem)(a) ==> self.hv_may_store(a)
        &&& self.safe() ==> post.safe()
    }

    /// A step of the hardware's own, between hv's steps, or one of hv's that the model doesn't take
    /// through the token (`hv_step`).
    pub open spec fn environment(self, post: State) -> bool {
        ||| self.background(post)
        ||| self.hv_step(post)
        ||| exists|c: CpuId| #[trigger] self.cpus.contains_key(c) && self.vmx_exit(post, c)
        ||| exists|c: CpuId| #[trigger] self.cpus.contains_key(c) && self.svm_exit(post, c)
        ||| exists|c: CpuId, msr: u32, value: u64| #[trigger]
            self.guest_msr_write(post, c, msr, value)
        ||| exists|c: CpuId| #[trigger] self.cpus.contains_key(c) && self.ap_start(post, c)
    }

    /// Whether the hardware may take this state to `post` by steps of its own.
    pub open spec fn environment_steps(self, post: State) -> bool {
        exists|trace: Seq<State>| #[trigger]
            trace.len() > 0 && trace[0] == self && trace.last() == post && forall|i: int|
                #![trigger trace[i]]
                0 <= i < trace.len() - 1 ==> trace[i].environment(trace[i + 1])
    }

    /// A write by hv of `value` to the word at `a` in memory that the hardware owns, as when hv
    /// edits a page table. No wrapper takes this step yet.
    pub open spec fn store(self, post: State, c: CpuId, a: PhysAddr, value: u64) -> bool {
        &&& self.hosts(c)
        &&& post == State {
            mem: |x: PhysAddr|
                if x == a {
                    value
                } else {
                    (self.mem)(x)
                },
            ..self
        }
    }

    /// Whether the region that the hardware owns at `base` may go back to hv: the hardware no
    /// longer uses it (`in_use`), as the AP trampoline's page between starts, a VMCB once no
    /// processor runs an SVM guest on it or is to load hv's state from it at a #VMEXIT, or, for a
    /// VMCS, it's inactive, and no processor out of the firmware has it as its current VMCS. The
    /// firmware's processors are left out, as in `owns_vmx_structures`: the model leaves their
    /// state open (`booted`), and no VMCS of hv's is current on one, since hv executes VM
    /// instructions only on the processors that it started. Tables, GDTs, and the other regions
    /// that the hardware only reads (`Purpose::Read`) don't go back yet.
    pub open spec fn reclaimable(self, base: PhysAddr) -> bool {
        match self.owned[base].purpose {
            Purpose::Table | Purpose::Read | Purpose::Descriptors => false,
            Purpose::Vmcs => !self.in_use(base) && forall|c: CpuId| #[trigger]
                self.cpus.contains_key(c) && !(self.cpus[c].activity is Firmware)
                    ==> self.cpus[c].current_vmcs() != Some(base),
            _ => !self.in_use(base),
        }
    }

    /// The state in which hv starts on its bootstrap processor `bsp`, with its page tables in the
    /// `size` bytes at `tables`, which the hardware owns: `bsp` runs hv, with interrupts disabled,
    /// GIF set, outside VMX operation, and with no guest mappings; every other processor runs the
    /// firmware; and there are no VMCSs.
    pub open spec fn booted(self, bsp: CpuId, tables: PhysAddr, size: nat) -> bool {
        let p = self.cpus[bsp];
        &&& self.cpus.contains_key(bsp)
        &&& p.activity is Host
        &&& !p.interrupts && p.gif
        &&& p.vmx is None
        &&& p.dr.len() == 4
        &&& p.tlb == no_mappings() && p.svm_tlb == no_svm_mappings()
        &&& forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) && c != bsp ==> self.cpus[c].activity is Firmware
        &&& self.vmcss.is_empty()
        &&& self.owned == Map::empty().insert(tables, Region { purpose: Purpose::Table, size })
        &&& self.labels == no_labels()
    }

    /// Whether the hardware owns the region at `base`, of `size` bytes or more, for `purpose`.
    pub open spec fn owns(self, base: PhysAddr, purpose: Purpose, size: u64) -> bool {
        &&& self.owned.contains_key(base)
        &&& self.owned[base].purpose == purpose
        &&& self.owned[base].size >= size
    }

    /// Whether the hardware owns each VMCS's region, for a VMCS.
    pub open spec fn owns_vmcss(self) -> bool {
        forall|v: PhysAddr| #[trigger]
            self.vmcss.contains_key(v) ==> self.owns(v, Purpose::Vmcs, PAGE)
    }

    /// Whether, for each processor in VMX operation, the hardware owns its VMXON region, for one;
    /// its current VMCS, if it has one, is a VMCS that's active on it (SDM Vol. 3C §27.1); and,
    /// while it runs a guest whose controls use an MSR bitmap, the hardware owns the bitmap, as
    /// memory that it only reads, since software mustn't change it then (§27.11.4). The
    /// firmware's processors are left out: the model leaves their state open (`booted`), and INIT
    /// resets it before hv starts them (`receives`).
    pub open spec fn owns_vmx_structures(self) -> bool {
        forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) && !(self.cpus[c].activity is Firmware) ==> {
                let p = self.cpus[c];
                &&& p.vmxon_region() matches Some(r) ==> self.owns(r, Purpose::Vmxon, PAGE)
                &&& p.current_vmcs() matches Some(v) ==> {
                    let controls = self.vmcss[v].controls();
                    &&& self.vmcss.contains_key(v)
                    &&& self.vmcss[v].active == Some(c)
                    &&& p.activity is Guest && controls.msr_bitmaps() ==> self.owns(
                        controls.msr_bitmap,
                        Purpose::Read,
                        PAGE,
                    )
                }
            }
    }

    /// Whether, for each processor that runs an SVM guest, the hardware owns the guest's VMCB, for
    /// one; the host VMCB, from which the trampoline loads hv's state at #VMEXIT, and the guest's
    /// MSR permission map, if it applies (APM §15.11), as memory that it only reads; and the
    /// processor's host save area, for one (§15.30.4).
    pub open spec fn owns_svm_structures(self) -> bool {
        forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) ==> match self.cpus[c].activity {
                Activity::SvmGuest { vmcb, host, controls, .. } => {
                    &&& self.owns(vmcb, Purpose::Vmcb, PAGE)
                    &&& self.owns(host, Purpose::Read, PAGE)
                    &&& controls.msr_prot ==> self.owns(controls.msrpm, Purpose::Read, MSRPM_SIZE)
                    &&& self.owns(self.cpus[c].hsave_pa, Purpose::HostSave, PAGE)
                },
                _ => true,
            }
    }

    /// Whether the hardware owns the page of the AP trampoline that each starting processor runs,
    /// for one (`Purpose::Trampoline`).
    pub open spec fn owns_trampolines(self) -> bool {
        forall|c: CpuId| #[trigger]
            self.cpus.contains_key(c) ==> match self.cpus[c].trampoline_page() {
                Some(page) => self.owns(page, Purpose::Trampoline, PAGE),
                None => true,
            }
    }
}

/// The hardware: its state, and the permissions to the regions of memory that it owns, by their
/// physical addresses. Only `boot` makes one, and hv gives the hardware a region, and takes it
/// back, through it.
pub tracked struct Hardware {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost state: State,
    #[allow(dead_code)]
    tracked memory: Map<PhysAddr, PointsToRaw>,
}

/// Two permissions to physical memory don't both cover address `a`.
proof fn lemma_overlap(tracked p: &mut PointsToRaw, tracked q: &mut PointsToRaw, a: PhysAddr)
    requires
        old(p).dom().contains(a as int),
        old(q).dom().contains(a as int),
    ensures
        false,
{
    broadcast use {vstd::layout::group_layout_axioms, vstd::layout::align_of_u8};

    let tracked mut p1 = PointsToRaw::empty(p.provenance());
    vstd::modes::tracked_swap(p, &mut p1);
    let tracked mut q1 = PointsToRaw::empty(q.provenance());
    vstd::modes::tracked_swap(q, &mut q1);
    let tracked (x, _) = p1.split(set![a as int]);
    let tracked (y, _) = q1.split(set![a as int]);
    assert(x.is_range(a as int, 1));
    assert(y.is_range(a as int, 1));
    let tracked mut tx = x.into_typed::<u8>(a as usize);
    let tracked ty = y.into_typed::<u8>(a as usize);
    tx.is_disjoint(&ty);
}

impl View for Hardware {
    type V = State;

    closed spec fn view(&self) -> State {
        self.state
    }
}

impl Hardware {
    /// Whether it holds the permission to each region that the hardware owns, and to nothing else.
    pub closed spec fn wf(self) -> bool {
        &&& self.memory.dom() == self.state.owned.dom()
        &&& forall|base: PhysAddr| #[trigger]
            self.memory.contains_key(base) ==> {
                &&& self.memory[base].is_range(base as int, self.state.owned[base].size as int)
                &&& self.memory[base].provenance() == physical()
                &&& self.state.owned[base].size > 0
            }
    }

    /// Whether the hardware owns, for what it is, each structure that it keeps or reads at a
    /// physical address that hv chose, so that hv changes it only through the token: each VMCS's
    /// region (`State::owns_vmcss`); each VMXON region, and each running VMX guest's MSR bitmap
    /// (`State::owns_vmx_structures`); each running SVM guest's VMCB and MSR permission map, its
    /// processor's host save area, and the host VMCB that the trampoline loads at #VMEXIT
    /// (`State::owns_svm_structures`); and the AP trampoline's page while a processor runs it
    /// (`State::owns_trampolines`). It leaves the paging structures that EPTPs and nested CR3s
    /// locate to invariants on what they map, since a walk may resume from an entry that a TLB
    /// caches rather than from the root; and it leaves out the structures that the model doesn't
    /// read: hv's own paging structures, descriptor tables, and TSSs, and the I/O bitmaps and
    /// permission maps.
    ///
    /// hv starts in a state that has it (`proofs::lemma_booted_ownership`), and `give` and
    /// `reclaim` keep it, but the wrappers don't require it yet. VMXON, VMCLEAR, VMPTRLD,
    /// VMLAUNCH, VMRESUME, and VMRUN may give the hardware a structure that it doesn't own, and so
    /// may the IPIs that hv or a guest sends, and an SVM guest's write to VM_HSAVE_PA; and the
    /// model leaves open what VMCLEAR and VMPTRLD of a VMCS that's active on another processor do.
    pub open spec fn ownership_inv(self) -> bool {
        &&& self@.owns_vmcss()
        &&& self@.owns_vmx_structures()
        &&& self@.owns_svm_structures()
        &&& self@.owns_trampolines()
    }

    /// Gives the hardware the region `region` of memory at `base`, which `perm` covers. What the
    /// region holds becomes unknown to the model, since `perm` doesn't track what hv wrote there.
    /// The hardware owned no region at `base`, since the token holds the permission to each one.
    pub proof fn give(tracked &mut self, base: PhysAddr, region: Region, tracked perm: PointsToRaw)
        requires
            old(self).wf(),
            region.size > 0,
            perm.is_range(base as int, region.size as int),
            perm.provenance() == physical(),
        ensures
            final(self).wf(),
            !old(self)@.owned.contains_key(base),
            final(self)@ == (State {
                owned: old(self)@.owned.insert(base, region),
                mem: final(self)@.mem,
                ..old(self)@
            }),
            forall|a: PhysAddr| #[trigger]
                (final(self)@.mem)(a) != (old(self)@.mem)(a) ==> base <= a < base + region.size,
            old(self).ownership_inv() ==> final(self).ownership_inv(),
    {
        let tracked mut perm = perm;
        if self.memory.contains_key(base) {
            let tracked mut mine = self.memory.tracked_remove(base);
            lemma_overlap(&mut mine, &mut perm, base);
        }
        self.memory.tracked_insert(base, perm);
        self.state = State { owned: self.state.owned.insert(base, region), ..self.state };
    }

    /// Leases root `r` to processor `c`, which leases no other root, and is about to run a guest on
    /// it (`Labels`).
    ///
    /// Trusted: hv leases only the roots of its guests' tables, whose walks, and what `c` caches
    /// under them, keep `State::safe` (docs/TRUSTED.md, "hv's steps without the hardware's token").
    #[verifier::external_body]
    pub(crate) proof fn lease(tracked &mut self, r: Root, c: CpuId)
        requires
            old(self).wf(),
            old(self)@.safe(),
            forall|l: Root| !(#[trigger] old(self)@.labels.leased.contains((l, c))),
        ensures
            final(self).wf(),
            final(self)@ == (State {
                labels: Labels {
                    roots: old(self)@.labels.roots.insert(r),
                    leased: old(self)@.labels.leased.insert((r, c)),
                    ..old(self)@.labels
                },
                ..old(self)@
            }),
            final(self)@.safe(),
    {
        unimplemented!()
    }

    /// Ends processor `c`'s leases (`Labels`), but that of the root of the guest that it runs, if
    /// it runs one (`State::released`).
    pub(crate) proof fn release(tracked &mut self, c: CpuId)
        requires
            old(self).wf(),
            old(self)@.safe(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.released(c),
            final(self)@.safe(),
    {
        let ghost s = self.state;
        self.state = self.state.released(c);
        isolation::proofs::lemma_release(s, c);
    }

    /// The memory that a permission covers, which hv is about to give the hardware (`give`), is in
    /// frames that hv keeps for itself (`Labels`), and holds no frame of hv's guests' tables or
    /// filters.
    ///
    /// Trusted: hv gives the hardware only memory that it keeps for itself, none of which holds its
    /// guests' tables or filters (docs/TRUSTED.md, "hv's steps without the hardware's token").
    #[verifier::external_body]
    pub(crate) proof fn hv_owned(tracked &self, tracked perm: &PointsToRaw)
        requires
            perm.provenance() == physical(),
        ensures
            forall|a: PhysAddr| #[trigger]
                perm.dom().contains(a as int) ==> {
                    &&& !self@.labels.tables.contains(frame_number(a))
                    &&& !self@.labels.filters.contains(frame_number(a))
                    &&& (self@.labels.frames)(frame_number(a)) is Hv
                },
    {
    }

    /// The page at `vmcb`, which hv is about to claim as one of its VMCBs (`claim`), isn't one
    /// already, is in a frame that hv keeps for itself, and holds no frame of hv's guests' tables
    /// or filters.
    ///
    /// Trusted: hv claims a page only while it holds it for a VMCB, which isn't claimed already,
    /// in memory that it keeps for itself, and it keeps its guests' tables and filters elsewhere
    /// (docs/TRUSTED.md, "hv's steps without the hardware's token").
    #[verifier::external_body]
    pub(crate) proof fn unclaimed(tracked &self, vmcb: PhysAddr)
        ensures
            !self@.labels.vmcbs.contains(vmcb),
            forall|a: PhysAddr|
                vmcb <= a < vmcb + PAGE ==> {
                    &&& !self@.labels.tables.contains(#[trigger] frame_number(a))
                    &&& !self@.labels.filters.contains(frame_number(a))
                    &&& (self@.labels.frames)(frame_number(a)) is Hv
                },
    {
    }

    /// Labels the page at `vmcb`, which hv keeps for itself, and which holds no frame of hv's
    /// guests' tables or filters, as a VMCB of hv's guests (`Labels`), which an SVM guest may run
    /// on, though hv keeps writing it. While it's one, hv's steps keep it so
    /// (`State::hv_store_step`).
    pub(crate) proof fn claim(tracked &mut self, vmcb: PhysAddr)
        requires
            old(self).wf(),
            old(self)@.safe(),
            forall|a: PhysAddr|
                vmcb <= a < vmcb + PAGE ==> {
                    &&& !old(self)@.labels.tables.contains(#[trigger] frame_number(a))
                    &&& !old(self)@.labels.filters.contains(frame_number(a))
                    &&& (old(self)@.labels.frames)(frame_number(a)) is Hv
                },
        ensures
            final(self).wf(),
            final(self)@ == (State {
                labels: Labels { vmcbs: old(self)@.labels.vmcbs.insert(vmcb), ..old(self)@.labels },
                ..old(self)@
            }),
            final(self)@.safe(),
    {
        let ghost s = self.state;
        self.state = State {
            labels: Labels { vmcbs: s.labels.vmcbs.insert(vmcb), ..s.labels },
            ..s
        };
        isolation::proofs::lemma_claim(s, vmcb);
    }

    /// Ends the label of the page at `vmcb` as a VMCB of hv's guests (`Labels`), as when the
    /// control block that held it goes, and the page may then hold a frame of the tables or the
    /// filters.
    pub(crate) proof fn unclaim(tracked &mut self, vmcb: PhysAddr)
        requires
            old(self).wf(),
            old(self)@.safe(),
        ensures
            final(self).wf(),
            final(self)@ == (State {
                labels: Labels { vmcbs: old(self)@.labels.vmcbs.remove(vmcb), ..old(self)@.labels },
                ..old(self)@
            }),
            final(self)@.safe(),
    {
        let ghost s = self.state;
        self.state = State {
            labels: Labels { vmcbs: s.labels.vmcbs.remove(vmcb), ..s.labels },
            ..s
        };
        isolation::proofs::lemma_unclaim(s, vmcb);
    }

    /// What processor `c` caches for SVM guests under ASID `asid` keeps within the frames of hv's
    /// guests' tables, and reaches only frames that the guest of the nested root `ncr3` may reach
    /// (`State::asid_ok`), as `c` is about to VMRUN on `ncr3` with `asid` and a TLB_CONTROL that
    /// flushes nothing.
    ///
    /// Trusted: hv's ASIDs give such a VMRUN only an ASID under which what `c` caches came from
    /// walks of the VMRUN's nested root since `c` last flushed it, and hv's steps keep what its
    /// edits of the root's tables drop, and the frames that it takes from the root's guest, from
    /// being reached until every processor that may cache them has flushed them (docs/TRUSTED.md,
    /// "Hardware models").
    #[verifier::external_body]
    pub(crate) proof fn stands(tracked &self, c: CpuId, asid: u32, ncr3: u64)
        ensures
            self@.asid_ok(c, asid, ncr3),
    {
    }

    /// Commits processor `c`, which runs hv, to a VMRUN on the nested root `ncr3` with ASID `asid`
    /// that flushes nothing (`Labels`), in place of any commitment that it had, as what it caches
    /// under `asid` keeps within what the guest of `ncr3` may reach (`stands`). hv's steps keep it
    /// so until the commitment ends (`uncommit`).
    pub(crate) proof fn commit(tracked &mut self, c: CpuId, asid: u32, ncr3: u64)
        requires
            old(self).wf(),
            old(self)@.safe(),
            old(self)@.hosts(c),
            old(self)@.asid_ok(c, asid, ncr3),
        ensures
            final(self).wf(),
            final(self)@ == (State {
                labels: Labels {
                    committed: old(self)@.labels.committed.filter(
                        |t: (CpuId, u32, u64)| t.0 != c,
                    ).insert((c, asid, ncr3)),
                    ..old(self)@.labels
                },
                ..old(self)@
            }),
            final(self)@.safe(),
    {
        let ghost s = self.state;
        self.state = State {
            labels: Labels {
                committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c).insert(
                    (c, asid, ncr3),
                ),
                ..s.labels
            },
            ..s
        };
        isolation::proofs::lemma_commit(s, c, asid, ncr3);
    }

    /// Ends processor `c`'s commitment to a VMRUN that flushes nothing (`Labels`), if it has one,
    /// as once the VMRUN is over.
    pub(crate) proof fn uncommit(tracked &mut self, c: CpuId)
        requires
            old(self).wf(),
            old(self)@.safe(),
        ensures
            final(self).wf(),
            final(self)@ == (State {
                labels: Labels {
                    committed: old(self)@.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c),
                    ..old(self)@.labels
                },
                ..old(self)@
            }),
            final(self)@.safe(),
    {
        let ghost s = self.state;
        self.state = State {
            labels: Labels {
                committed: s.labels.committed.filter(|t: (CpuId, u32, u64)| t.0 != c),
                ..s.labels
            },
            ..s
        };
        isolation::proofs::lemma_uncommit(s, c);
    }

    /// Catches the token's state up with the hardware's, through the steps of the hardware's own,
    /// and hv's without the token, since the token last changed (`State::environment_steps`), as
    /// the wrappers of the VM instructions do before their own step. The labels in the state
    /// that it catches up with are hv's, as of this step, and its processors' caches are the
    /// hardware's, for the trusted steps that read them (`lease`, `unclaimed`, `hv_owned`,
    /// `stands`).
    ///
    /// Trusted: the hardware's state is one that such steps reach (docs/TRUSTED.md, "The
    /// machine").
    #[verifier::external_body]
    pub(crate) proof fn sync(tracked &mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self)@.environment_steps(final(self)@),
    {
        unimplemented!()
    }

    /// Catches the token's state up with the hardware's, as `sync` does, on processor `c`, which
    /// runs hv as it takes this step.
    ///
    /// Trusted: as for `sync`, and `c` is the processor that takes this step (docs/TRUSTED.md, "The
    /// machine").
    #[verifier::external_body]
    pub(crate) proof fn sync_on(tracked &mut self, c: CpuId)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self)@.environment_steps(final(self)@),
            final(self)@.hosts(c),
    {
        unimplemented!()
    }

    /// Takes back the region that the hardware owns at `base`, which it no longer uses. A VMCS's
    /// region stops being a VMCS.
    pub proof fn reclaim(tracked &mut self, base: PhysAddr) -> (tracked perm: PointsToRaw)
        requires
            old(self).wf(),
            old(self)@.owned.contains_key(base),
            old(self)@.reclaimable(base),
        ensures
            final(self).wf(),
            final(self)@ == (State {
                owned: old(self)@.owned.remove(base),
                vmcss: old(self)@.vmcss.remove(base),
                ..old(self)@
            }),
            perm.is_range(base as int, old(self)@.owned[base].size as int),
            perm.provenance() == physical(),
            old(self).ownership_inv() ==> final(self).ownership_inv(),
    {
        let tracked perm = self.memory.tracked_remove(base);
        self.state = State {
            owned: self.state.owned.remove(base),
            vmcss: self.state.vmcss.remove(base),
            ..self.state
        };
        perm
    }
}

/// The hardware when hv starts, on its bootstrap processor, which runs hv with its page tables in
/// the `size` bytes at physical address `tables`; and the permission to the rest of physical
/// memory but address 0, which no permission covers (`PointsToRaw::into_typed` takes it that none
/// does). Returns the bootstrap processor too.
///
/// The model doesn't account for the memory that the firmware's GDT, IDT, and TSS, which the
/// processor still uses, take: the permission covers them until hv loads its own.
///
/// # Safety
///
/// hv calls this once, through `machine::start`, on its bootstrap processor, before it starts
/// another, and `tables` and `size` cover the page tables that CR3 points to, which aren't at
/// address 0.
#[verifier::external_body]
// Only ghost code reads `tables` and `size`, and plain builds erase ghost code.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn boot(tables: u64, size: u64) -> (r: (
    Ghost<CpuId>,
    Tracked<Hardware>,
    Tracked<PointsToRaw>,
))
    ensures
        r.1@.wf(),
        r.1@@.booted(r.0@, tables, size as nat),
        r.2@.provenance() == physical(),
        r.2@.dom() == set_int_range(1, PHYS_END).difference(
            set_int_range(tables as int, tables + size),
        ),
{
    (Ghost::assume_new(), Tracked::assume_new(), Tracked::assume_new())
}

// The control registers (`cr`).
/// Reads CR0.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn read_cr0() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR0 has no side effects.
    unsafe { asm!("mov {}, cr0", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR0.
///
/// Modeled by `State::write_cr0`.
///
/// # Safety
///
/// `value` keeps protected mode, paging, and caching configured as the code that runs afterwards
/// relies on.
#[verifier::external_body]
pub unsafe fn write_cr0(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the new configuration is sound.
    unsafe { asm!("mov cr0, {}", in(reg) value, options(nostack, preserves_flags)) };
}

/// Reads CR2: the linear address of the last page fault.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn read_cr2() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR2 has no side effects.
    unsafe { asm!("mov {}, cr2", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR2, which only reports page faults. No VM transition loads or saves CR2, so
/// hv switches it between its guests in software.
///
/// Modeled by `State::write_cr2`.
#[verifier::external_body]
pub fn write_cr2(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: CR2 holds what the next read returns until a page fault replaces it; the write
    // configures nothing and touches no memory.
    unsafe { asm!("mov cr2, {}", in(reg) value, options(nomem, nostack, preserves_flags)) };
}

/// Reads CR3.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn read_cr3() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR3 has no side effects.
    unsafe { asm!("mov {}, cr3", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR3, which switches to the paging structures that it locates. Which TLB
/// entries the write invalidates depends on CR4.PCIDE (SDM Vol. 3A §5.10.4.1): with PCIDE = 0,
/// those of PCID 0 that aren't global; with PCIDE = 1, those of the PCID in bits 11:0 that aren't
/// global, unless bit 63 is set, in which case none.
///
/// Modeled by `State::write_cr3`.
///
/// # Safety
///
/// The paging structures stay in place while CR3 locates them, and they map the code, stack, and
/// data that run and are used afterwards at the addresses that the code expects. Any translation
/// that the write leaves in the TLB still holds for the code that runs afterwards, or the caller
/// invalidates it.
#[verifier::external_body]
pub unsafe fn write_cr3(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the new address space is sound.
    unsafe { asm!("mov cr3, {}", in(reg) value, options(nostack, preserves_flags)) };
}

/// Reads CR4.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn read_cr4() -> u64
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading CR4 has no side effects.
    unsafe { asm!("mov {}, cr4", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// Writes `value` to CR4.
///
/// Modeled by `State::write_cr4`.
///
/// # Safety
///
/// The processor supports every feature that `value` enables. Afterwards, hv's running state is
/// what the code that runs next expects: its page tables and their protections (CR0.WP, CR4.SMEP
/// and CR4.SMAP, EFER.NXE), the memory types that its mappings assume (IA32_PAT and the MTRRs),
/// its descriptor tables and task-state segment, its stacks, and the GS base, which locates its
/// per-CPU data. Through CR4, that means keeping paging's mode (PAE, LA57, PCIDE) and turning on
/// nothing that changes how hv's own accesses, returns, or events work, such as protection keys
/// for supervisor pages, CET, or FRED.
#[verifier::external_body]
pub unsafe fn write_cr4(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the processor supports the new configuration, and that
    // hv's running state stays what the code that runs next expects.
    unsafe { asm!("mov cr4, {}", in(reg) value, options(nostack, preserves_flags)) };
}

// The debug registers (`dr`).
/// Reads debug-address register DR`n`.
///
/// Modeled by `State::unchanged`, after `State::general_detect` if DR7.GD is set.
#[verifier::external_body]
pub fn read_dr(n: u8) -> u64
    requires
        n < 4,
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: reading a debug register has no side effects.
    unsafe {
        match n {
            0 => asm!("mov {}, dr0", out(reg) value, options(nomem, nostack, preserves_flags)),
            1 => asm!("mov {}, dr1", out(reg) value, options(nomem, nostack, preserves_flags)),
            2 => asm!("mov {}, dr2", out(reg) value, options(nomem, nostack, preserves_flags)),
            _ => asm!("mov {}, dr3", out(reg) value, options(nomem, nostack, preserves_flags)),
        }
    }
    value
}

/// Writes `value` to debug-address register DR`n`. Any 64-bit value goes: the processor doesn't
/// check that it's canonical, and a breakpoint at an address that isn't never matches.
///
/// Modeled by `State::write_dr`, after `State::general_detect` if DR7.GD is set.
#[verifier::external_body]
pub fn write_dr(n: u8, value: u64)
    requires
        n < 4,
    opens_invariants none
    no_unwind
{
    // SAFETY: a debug-address register holds an address that a breakpoint matches, and arms
    // nothing unless DR7 enables it; the write touches no memory.
    unsafe {
        match n {
            0 => asm!("mov dr0, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            1 => asm!("mov dr1, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            2 => asm!("mov dr2, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
            _ => asm!("mov dr3, {}", in(reg) value, options(nomem, nostack, preserves_flags)),
        }
    }
}

/// Reads DR6. Its bits 63:32 are reserved and read as 0.
///
/// Modeled by `State::unchanged`, after `State::general_detect` if DR7.GD is set.
#[verifier::external_body]
pub fn read_dr6() -> (value: u64)
    ensures
        value >> 32 == 0,
    opens_invariants none
    no_unwind
{
    let value: u64;
    // SAFETY: reading DR6 has no side effects.
    unsafe { asm!("mov {}, dr6", out(reg) value, options(nomem, nostack, preserves_flags)) };
    value
}

/// The bits of DR6 that every processor keeps as a MOV to DR6 writes them: B0 to B3 (bits 0 to 3),
/// BD (bit 13), BS (bit 14), and BT (bit 15). Of the others, bits 4 to 10 and 17 to 31 read as 1,
/// and bit 12 and bits 63:32 as 0; BLD (bit 11) and RTM (bit 16) are kept with OS bus-lock
/// detection and RTM, and otherwise read as 1 (SDM Vol. 3B §20.2.3). So on a processor with
/// neither, writing 0 reads back as 0xffff_0ff0.
pub const DR6_HELD: u64 = 0xe00f;

/// Writes `value` to DR6, whose bits 63:32 are reserved: setting one raises #GP. DR6 keeps only
/// some of the bits as written ([`DR6_HELD`]).
///
/// Modeled by `State::write_dr6`, after `State::general_detect` if DR7.GD is set.
#[verifier::external_body]
pub fn write_dr6(value: u64)
    requires
        value >> 32 == 0,
    opens_invariants none
    no_unwind
{
    // SAFETY: DR6 only reports debug conditions, and the write touches no memory.
    unsafe { asm!("mov dr6, {}", in(reg) value, options(nomem, nostack, preserves_flags)) };
}

/// DR7's GD (bit 13), with which an access of a debug register raises a general-detect #DB (SDM
/// Vol. 3B §20.2.4).
pub const DR7_GD: u64 = 0x2000;

/// DR7's value at reset, which enables no breakpoint (SDM Vol. 3B §20.2.4).
pub const DR7_RESET: u64 = 0x400;

/// The bits of DR7 that every processor keeps as a MOV to DR7 writes them: L0 to G3, LE, and GE
/// (bits 0 to 9), GD (bit 13), and R/W0 to LEN3 (bits 16 to 31). Of the others, bit 10 reads as
/// 1, and bit 12, bits 14 and 15, and bits 63:32 as 0; RTM (bit 11) is kept with RTM, and
/// otherwise reads as 0 (SDM Vol. 3B §20.2.4).
pub const DR7_HELD: u64 = 0xffff_23ff;

/// Writes `value` to DR7, whose bits 63:32 are reserved: setting one raises #GP. DR7 keeps only
/// some of the bits as written ([`DR7_HELD`]). hv sets no breakpoint of its own, so it writes DR7
/// only to test its #DB handler, and to reset DR7 after.
///
/// Modeled by `State::write_dr7`, after `State::general_detect` if DR7.GD is set.
///
/// # Safety
///
/// `value` sets no reserved bit and enables no breakpoint, and it sets GD only if hv's #DB handler
/// resumes the general-detect #DB that the next access of a debug register then raises.
#[verifier::external_body]
pub unsafe fn write_dr7(value: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that DR7 takes the value, which arms nothing that hv doesn't
    // handle; the write touches no memory.
    unsafe { asm!("mov dr7, {}", in(reg) value, options(nomem, nostack, preserves_flags)) };
}

/// Sets DR7 to its value at reset with GD, then writes `value` to DR0 through RAX, or with `rex`
/// through R8, which takes a REX prefix, and then reads DR7 and DR6. Gives the MOV to DR0's
/// address, and what DR7 and DR6 read. With GD, the MOV raises a general-detect #DB, whose
/// delivery clears GD, and which hv's #DB handler resumes at the MOV, so that it completes.
///
/// Modeled by `State::write_dr7`, `State::general_detect`, `State::write_dr` with `n` 0, and
/// `State::unchanged`, in turn, after `State::general_detect` if DR7.GD is set to begin with.
///
/// # Safety
///
/// The processor runs on hv's IDT, whose #DB handler resumes a general-detect #DB at the MOV that
/// raised it.
#[verifier::external_body]
pub unsafe fn general_detect_write_dr0(value: u64, rex: bool) -> (u64, u64, u64)
    opens_invariants none
    no_unwind
{
    let (at, dr7, dr6): (u64, u64, u64);
    // Not `nomem`, since the handler writes memory.
    // SAFETY: GD arms only the general-detect #DB of the MOV that follows, which hv's handler
    // resumes, and DR7 enables no breakpoint, so DR0 arms nothing.
    unsafe {
        if rex {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov dr0, r8",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                in("r8") value,
                options(nostack, preserves_flags),
            );
        } else {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov dr0, rax",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                in("rax") value,
                options(nostack, preserves_flags),
            );
        }
    }
    (at, dr7, dr6)
}

/// Sets DR7 to its value at reset with GD, then reads DR0 through RAX, or with `rex` through R8,
/// which takes a REX prefix, and then reads DR7 and DR6. Gives the MOV from DR0's address, what DR7
/// and DR6 read, and what DR0 read. With GD, the MOV raises a general-detect #DB, as for
/// [`general_detect_write_dr0`].
///
/// Modeled by `State::write_dr7`, `State::general_detect`, and `State::unchanged`, in turn, after
/// `State::general_detect` if DR7.GD is set to begin with.
///
/// # Safety
///
/// As for [`general_detect_write_dr0`].
#[verifier::external_body]
pub unsafe fn general_detect_read_dr0(rex: bool) -> (u64, u64, u64, u64)
    opens_invariants none
    no_unwind
{
    let (at, dr7, dr6, value): (u64, u64, u64, u64);
    // Not `nomem`, since the handler writes memory.
    // SAFETY: GD arms only the general-detect #DB of the MOV that follows, which hv's handler
    // resumes, and reading DR0 has no side effects.
    unsafe {
        if rex {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov r8, dr0",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                out("r8") value,
                options(nostack, preserves_flags),
            );
        } else {
            asm!(
                "lea {at}, [rip + 2f]",
                "mov dr7, {gd}",
                "2:",
                "mov rax, dr0",
                "mov {dr7}, dr7",
                "mov {dr6}, dr6",
                gd = in(reg) DR7_RESET | DR7_GD,
                at = out(reg) at,
                dr7 = out(reg) dr7,
                dr6 = out(reg) dr6,
                out("rax") value,
                options(nostack, preserves_flags),
            );
        }
    }
    (at, dr7, dr6, value)
}

// Halting, the caches, and XCR0 (`cpu`).
/// Halts the processor until the next interrupt, NMI, SMI, or INIT. It isn't `nomem`, so the
/// compiler doesn't move memory accesses across it: the handler of the event that ends the halt
/// may read what hv stored before it, or store what hv reads after it.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn halt()
    opens_invariants none
    no_unwind
{
    // SAFETY: `hlt` only waits; execution continues after the event that ends the halt.
    unsafe { asm!("hlt", options(nostack, preserves_flags)) };
}

/// Writes back every modified line of the processor's caches to memory, then invalidates them
/// (`wbinvd`). It isn't `nomem`, so the compiler doesn't move memory accesses across it.
///
/// Modeled by `State::unchanged`.
#[verifier::external_body]
pub fn wbinvd()
    opens_invariants none
    no_unwind
{
    // SAFETY: `wbinvd` writes modified lines back before it drops them, so memory keeps every
    // value that software stored; it only takes time.
    unsafe { asm!("wbinvd", options(nostack, preserves_flags)) };
}

/// Sets XCR0 to `value` (`xsetbv` with ECX = 0). Verified code can't call it: hv's proofs take what a
/// processor holds in XCR0 from a token (hv-virt's `Held`), which only the calls that take it along
/// may change (T6). Those are hv's glue's, which isn't verified.
///
/// Modeled by `State::xsetbv`.
///
/// # Safety
///
/// The processor must support every state component that `value` enables, in a combination that
/// `xsetbv` accepts (SDM Vol. 2C, XSETBV), and the code that runs afterwards must be sound with
/// the XSAVE states that `value` enables: they change what `xsave` and its variants write.
#[verifier::external_body]
pub unsafe fn xsetbv(value: u64)
    requires
        false,
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that the processor takes the value, and that it's sound.
    unsafe {
        asm!(
            "xsetbv",
            in("ecx") 0u32,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
}

// The system descriptor tables (`segment`).
/// Loads GDTR with the descriptor table at linear address `base`, whose last byte is at
/// `base + limit`.
///
/// Modeled by `State::load_gdt`.
///
/// # Safety
///
/// The table holds valid descriptors for every selector in use, and it stays in place while GDTR
/// locates it.
#[verifier::external_body]
pub unsafe fn load_gdt(base: u64, limit: u16)
    opens_invariants none
    no_unwind
{
    let operand = TableRegister { limit, base };
    // SAFETY: the caller guarantees that the table is valid and stays in place.
    unsafe { asm!("lgdt [{}]", in(reg) &operand, options(readonly, nostack, preserves_flags)) };
}

/// Loads IDTR with the interrupt descriptor table at linear address `base`, whose last byte is at
/// `base + limit`.
///
/// Modeled by `State::load_idt`.
///
/// # Safety
///
/// The table's gates lead to handlers that can take every interrupt and exception that may occur,
/// and the table stays in place while IDTR locates it.
#[verifier::external_body]
pub unsafe fn load_idt(base: u64, limit: u16)
    opens_invariants none
    no_unwind
{
    let operand = TableRegister { limit, base };
    // SAFETY: the caller guarantees that the table is valid and stays in place.
    unsafe { asm!("lidt [{}]", in(reg) &operand, options(readonly, nostack, preserves_flags)) };
}

/// Loads the task register with `selector`, which marks the TSS descriptor that it selects busy.
///
/// Modeled by `State::load_tr`.
///
/// # Safety
///
/// `selector` selects an available TSS descriptor in the GDT, and the TSS stays in place while the
/// task register locates it.
#[verifier::external_body]
pub unsafe fn load_tr(selector: u16)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the descriptor and the TSS are valid.
    unsafe { asm!("ltr {:x}", in(reg) selector, options(nostack, preserves_flags)) };
}

// The MSRs (`msr`).
/// Reads the MSR `msr`.
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// The MSR must exist, and reading it must have no side effect that can break memory safety. The
/// compiler may move memory accesses across the read.
#[verifier::external_body]
pub unsafe fn read_msr(msr: u32) -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") msr,
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Writes `value` to the MSR `msr`, and returns the write's record. Verified code writes here only
/// the MSRs whose writes the model takes in (`msr::writable`), and IA32_DEBUGCTL (1D9H) takes only
/// 0, hv's own value, on which the guests' entries under SVM count. Nor does it write VM_HSAVE_PA
/// here, which VMRUN's contract counts on (`vmrun_guest`): only the machine writes it, with the
/// base of a host save area that the hardware owns (`write_hsave_pa`).
///
/// Modeled by `State::write_msr`.
///
/// # Safety
///
/// The MSR must exist and accept `value`. Afterwards, hv's running state is what the code that runs
/// next expects: its page tables and their protections (CR0.WP, CR4.SMEP and CR4.SMAP, EFER.NXE),
/// the memory types that its mappings assume (IA32_PAT and the MTRRs), its descriptor tables and
/// task-state segment, its stacks, and the GS base, which locates its per-CPU data. hv has no user
/// mode and runs neither SYSCALL nor SYSENTER, so their MSRs aren't part of that state.
#[verifier::external_body]
pub unsafe fn write_msr(msr: u32, value: u64) -> (w: Tracked<Written>)
    requires
        writable(msr),
        !switched(msr),
        msr != MSR_VM_HSAVE_PA,
        msr == 0x1d9 ==> value == 0,
    ensures
        w@.msr() == msr,
        w@.value() == value,
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that the MSR takes the value, and that hv's running state stays
    // what the code that runs next expects.
    unsafe {
        asm!(
            "wrmsr",
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
    Tracked::assume_new()
}

/// Writes `value` to VM_HSAVE_PA (C0010117H), the physical address of the processor's host save
/// area, where VMRUN stores hv's state and #VMEXIT loads it back (APM Vol. 2 §15.30.4). Only the
/// machine calls it (`machine::Core::set_host_save`), with the base of a host save area that the
/// hardware owns, and verified code can't write the MSR otherwise (`write_msr`, `try_write_msr`),
/// so that VMRUN, whose contract counts on the MSR (`vmrun_guest`), stores hv's state only in such
/// an area.
///
/// Modeled by `State::write_msr`.
///
/// # Safety
///
/// The processor supports SVM, and `value` is 4-KByte aligned and below its maximum physical
/// address, as VM_HSAVE_PA takes them.
#[verifier::external_body]
pub(crate) unsafe fn write_hsave_pa(value: u64)
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that VM_HSAVE_PA exists and takes the value, which changes none
    // of hv's running state.
    unsafe {
        asm!(
            "wrmsr",
            in("ecx") MSR_VM_HSAVE_PA,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
}

/// Writes `value` to the MSR `msr` if the processor takes it, and returns whether it did. A write
/// that the processor refuses with #GP, such as one to an MSR that it doesn't have or one that
/// sets a reserved bit, changes nothing: hv's #GP handler resumes after the `wrmsr`, through the
/// entry that this adds to the `.hv_fixup` table (the fault's address, then the resume address).
/// Verified code writes here only the MSRs that it may write with [`write_msr`], which don't
/// include VM_HSAVE_PA, and IA32_DEBUGCTL takes here only values within its freezes (bits 11 and
/// 14, which hv-vmx tries at startup), which leave its branch trace store off.
///
/// Modeled by `State::try_write_msr`.
///
/// # Safety
///
/// If the processor takes the write, hv's running state is afterwards what the code that runs next
/// expects, as for [`write_msr`]. The processor must run on hv's IDT, whose #GP handler resumes at
/// the fixups.
#[verifier::external_body]
pub unsafe fn try_write_msr(msr: u32, value: u64) -> bool
    requires
        writable(msr),
        !switched(msr),
        msr != MSR_VM_HSAVE_PA,
        msr == 0x1d9 ==> value & !0x4800 == 0,
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    let ok: u32;
    // SAFETY: the caller guarantees that hv's running state stays what the code that runs next
    // expects if the processor takes the write, and that a #GP at the `wrmsr` resumes at the label
    // after it, with `ok` still 0.
    unsafe {
        asm!(
            "xor {ok:e}, {ok:e}",
            "2:",
            "wrmsr",
            "mov {ok:e}, 1",
            "3:",
            ".pushsection .hv_fixup, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            ok = out(reg) ok,
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
        );
    }
    ok != 0
}

/// Reads the MSR `msr` if the processor has it: `None` if the `rdmsr` faults with #GP, as it does
/// for an MSR that the processor doesn't have. hv's #GP handler resumes after the `rdmsr`, through
/// the entry that this adds to the `.hv_fixup` table, as for [`try_write_msr`].
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// If the processor has the MSR, reading it must have no side effect that can break memory safety,
/// as for [`read_msr`]. The processor must run on hv's IDT, whose #GP handler resumes at the
/// fixups.
#[verifier::external_body]
pub unsafe fn try_read_msr(msr: u32) -> Option<u64>
    opens_invariants none
    no_unwind
{
    let (low, high, ok): (u32, u32, u32);
    // SAFETY: the caller guarantees that reading the MSR is harmless, and that a #GP at the
    // `rdmsr` resumes at the label after it, with `ok` still 0.
    unsafe {
        asm!(
            "xor {ok:e}, {ok:e}",
            "2:",
            "rdmsr",
            "mov {ok:e}, 1",
            "3:",
            ".pushsection .hv_fixup, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            ok = out(reg) ok,
            in("ecx") msr,
            out("eax") low,
            out("edx") high,
        );
    }
    if ok != 0 {
        Some((u64::from(high) << 32) | u64::from(low))
    } else {
        None
    }
}

// Port I/O (`port`).
/// Reads a byte from I/O port `port`.
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// Reading the port must have no side effect that can break memory safety: some devices act on a
/// read, for example by starting a DMA transfer into memory that hv uses.
#[verifier::external_body]
pub unsafe fn read_port_u8(port: u16) -> u8
    opens_invariants none
    no_unwind
{
    let value: u8;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in al, dx", out("al") value, in("dx") port, options(nostack, preserves_flags)) };
    value
}

/// Reads a doubleword from I/O port `port`.
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// Reading the port has no side effect that can break memory safety.
#[verifier::external_body]
pub unsafe fn read_port_u32(port: u16) -> u32
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in eax, dx", out("eax") value, in("dx") port, options(nostack, preserves_flags))
    };
    value
}

/// Reads a word from I/O port `port`.
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// Reading the port has no side effect that can break memory safety.
#[verifier::external_body]
pub unsafe fn read_port_u16(port: u16) -> u16
    opens_invariants none
    no_unwind
{
    let value;
    // SAFETY: the caller guarantees that the read is harmless.
    unsafe { asm!("in ax, dx", out("ax") value, in("dx") port, options(nostack, preserves_flags)) };
    value
}

/// Writes `value` to I/O port `port`, which verified code keeps out of PCI's configuration ports
/// (`port::touches_config`).
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_port_u8(port: u16, value: u8)
    requires
        !touches_config(port, 1),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, al", in("dx") port, in("al") value, options(nostack, preserves_flags)) };
}

/// Writes the word `value` to I/O ports `port` and `port + 1`, which verified code keeps out of
/// PCI's configuration ports (`port::touches_config`).
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_port_u16(port: u16, value: u16)
    requires
        !touches_config(port, 2),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, ax", in("dx") port, in("ax") value, options(nostack, preserves_flags)) };
}

/// Writes the doubleword `value` to I/O ports `port` to `port + 3`, which verified code keeps out
/// of PCI's configuration ports (`port::touches_config`).
///
/// Modeled by `State::unchanged`.
///
/// # Safety
///
/// The write must have no side effect that can break memory safety, such as a DMA transfer into
/// memory that hv uses.
#[verifier::external_body]
pub unsafe fn write_port_u32(port: u16, value: u32)
    requires
        !touches_config(port, 4),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the write is harmless.
    unsafe { asm!("out dx, eax", in("dx") port, in("eax") value, options(nostack, preserves_flags))
    };
}

// VMX (`vmx`).
/// Enters the guest of the current VMCS, with VMLAUNCH if `resume` is 0 and VMRESUME if it's 1,
/// after loading its general-purpose registers from `gprs`, unless the gate at `gate` isn't 0 (a
/// null `gate` is no gate), and with the mitigations that `switch` turns on. Returns 1 on
/// VMfailInvalid, 2 on VMfailValid, and 3 for a gate that isn't 0. Otherwise the next VM exit
/// returns 0 from here through `vm_exit`, with the guest's registers saved in `gprs`: the
/// trampoline points the host RSP field at its own stack frame, which holds `gprs`, `resume`,
/// `gate`, the selector for VERW, `switch`, and hv's callee-saved registers. The labels avoid the
/// digits 0 and 1, which Intel syntax reads as binary in `1b`-style references.
///
/// The entry window, from `hv_entry_window_start` to `hv_entry_window_end`, is restartable: it
/// reads the gate, then loads the guest's IA32_SPEC_CTRL and flushes the L1 data cache if `switch`
/// says so, loads the guest's registers, runs VERW if `switch` says so, and enters. It reads what
/// it uses from the frame, at RSP, which it doesn't change, and from `switch`, and it stores
/// nothing in memory, and the MSRs that it writes take the same values each time. hv's NMI handler
/// moves an NMI that interrupts the window back to its start, so the gate's check repeats after
/// the NMI, and a gate that the NMI's handling set keeps hv from entering. A VMLAUNCH that failed
/// leaves its `jmp` in the window, and the repeat fails the same way. The paths that don't enter
/// load hv's IA32_SPEC_CTRL back, and fence before they return.
///
/// Modeled by `State::vm_entry`, and the VM exit that it returns at by `State::vmx_exit`.
///
/// # Safety
///
/// As for its callers, `vmlaunch` and `vmresume`: the current VMCS's host-state fields hold this
/// processor's state, with `exit_rip()` in the host RIP field (this sets the host RSP field to its
/// own frame); its controls and guest state keep the guest within what it may use; `gprs` points
/// to the guest's registers, valid for reads and writes until it returns; `gate` is null or points
/// to a gate that stays valid for reads until it returns; and `switch` points to this processor's
/// mitigation switch, valid for reads and writes until it returns, whose mitigations the
/// processor supports.
#[verifier::external]
// `#[unsafe(naked)]`, spelled so that verusfmt 0.7.4 can parse it.
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn vm_enter(
    gprs: *mut VmxGprs,
    resume: u64,
    gate: *const AtomicU32,
    switch: *mut VmxSwitch,
) -> u64 {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "push rcx",
        // VERW takes its selector from memory, which the window reads at RSP.
        "movzx eax, word ptr [rcx + {verw_selector}]",
        "push rax",
        "push rdx",
        "push rsi",
        "push rdi",
        "mov rax, {host_rsp}",
        "vmwrite rax, rsp",
        "jbe 3f",
        ".global hv_entry_window_start",
        "hv_entry_window_start:",
        "mov rax, [rsp + 16]",
        "test rax, rax",
        "jz 6f",
        "cmp dword ptr [rax], 0",
        "jne 5f",
        "6:",
        "mov rsi, [rsp + 32]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 7f",
        "mov rax, [rsi + {guest_spec_ctrl}]",
        "cmp rax, [rsi + {host_spec_ctrl}]",
        "je 7f",
        "mov rdx, rax",
        "shr rdx, 32",
        "mov ecx, {ia32_spec_ctrl}",
        "wrmsr",
        "7:",
        "cmp byte ptr [rsi + {flush_l1d}], 0",
        "je 8f",
        "mov ecx, {ia32_flush_cmd}",
        "mov eax, 1",
        "xor edx, edx",
        "wrmsr",
        "8:",
        // ZF says whether to skip VERW, and BT puts `resume` in CF, which picks VMLAUNCH or
        // VMRESUME; BT and the loads keep ZF, and VERW keeps CF. RDI, the pointer, goes last.
        "cmp byte ptr [rsi + {verw}], 0",
        "bt qword ptr [rsp + 8], 0",
        "mov rdi, [rsp]",
        "mov rax, [rdi]",
        "mov rcx, [rdi + 8]",
        "mov rdx, [rdi + 16]",
        "mov rbx, [rdi + 24]",
        "mov rbp, [rdi + 40]",
        "mov rsi, [rdi + 48]",
        "mov r8, [rdi + 64]",
        "mov r9, [rdi + 72]",
        "mov r10, [rdi + 80]",
        "mov r11, [rdi + 88]",
        "mov r12, [rdi + 96]",
        "mov r13, [rdi + 104]",
        "mov r14, [rdi + 112]",
        "mov r15, [rdi + 120]",
        "mov rdi, [rdi + 56]",
        "jz 9f",
        "verw word ptr [rsp + 24]",
        "9:",
        "jc 2f",
        "vmlaunch",
        "jmp 3f",
        "2:",
        "vmresume",
        ".global hv_entry_window_end",
        "hv_entry_window_end:",
        // The entry failed: CF for VMfailInvalid, ZF for VMfailValid.
        "3:",
        "mov ebx, 1",
        "jc 4f",
        "mov ebx, 2",
        "jmp 4f",
        // The gate is closed: no entry.
        "5:",
        "mov ebx, 3",
        // No guest ran, but the window may have loaded its IA32_SPEC_CTRL.
        "4:",
        "mov rsi, [rsp + 32]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 22f",
        "mov ecx, {ia32_spec_ctrl}",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        // Both paths fence: hv's return runs, even speculatively, only with hv's value in place
        // and once a skip of the write that the processor mispredicted has resolved.
        "22:",
        "lfence",
        "mov eax, ebx",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        host_rsp = const FIELD_HOST_RSP,
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        ia32_flush_cmd = const IA32_FLUSH_CMD,
        guest_spec_ctrl = const offset_of!(VmxSwitch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(VmxSwitch, host_spec_ctrl),
        verw_selector = const offset_of!(VmxSwitch, verw_selector),
        spec_ctrl = const offset_of!(VmxSwitch, spec_ctrl),
        flush_l1d = const offset_of!(VmxSwitch, flush_l1d),
        verw = const offset_of!(VmxSwitch, verw),
    );
}

/// The exit path of `vm_enter`, which the host RIP field of every VMCS points at (`exit_rip`). A VM
/// exit arrives with RSP at `vm_enter`'s frame, so this saves the guest's registers in its `gprs`
/// and clears them from the processor's, so that no speculation uses them. Then, with the
/// mitigations that the frame's `switch` turns on, before hv's first return or indirect branch, it
/// fills the return stack buffer with 32 entries that lead to speculation barriers, saves the
/// guest's IA32_SPEC_CTRL in `switch` and loads hv's, and overwrites the branch history with Intel's
/// sequence. Every path then fences, so that a skip of these that the processor mispredicted
/// resolves before that first return. It restores hv's callee-saved registers and returns 0 to
/// `vm_enter`'s caller. It's never called.
///
/// Modeled by `State::vmx_exit`.
#[verifier::external]
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn vm_exit() {
    naked_asm!(
        "push rdi",
        "mov rdi, [rsp + 8]",
        "mov [rdi], rax",
        "mov [rdi + 8], rcx",
        "mov [rdi + 16], rdx",
        "mov [rdi + 24], rbx",
        "mov [rdi + 40], rbp",
        "mov [rdi + 48], rsi",
        "mov [rdi + 64], r8",
        "mov [rdi + 72], r9",
        "mov [rdi + 80], r10",
        "mov [rdi + 88], r11",
        "mov [rdi + 96], r12",
        "mov [rdi + 104], r13",
        "mov [rdi + 112], r14",
        "mov [rdi + 120], r15",
        "pop rax",
        "mov [rdi + 56], rax",
        "xor eax, eax",
        "xor ecx, ecx",
        "xor edx, edx",
        "xor ebx, ebx",
        "xor ebp, ebp",
        "xor esi, esi",
        "xor edi, edi",
        "xor r8d, r8d",
        "xor r9d, r9d",
        "xor r10d, r10d",
        "xor r11d, r11d",
        "xor r12d, r12d",
        "xor r13d, r13d",
        "xor r14d, r14d",
        "xor r15d, r15d",
        "mov rsi, [rsp + 32]",
        // RSB stuffing (Intel's retpoline guidance, ID 758357): each call leaves an entry that
        // leads a mispredicted return to a speculation barrier.
        "cmp byte ptr [rsi + {fill_rsb}], 0",
        "je 32f",
        ".rept 32",
        "call 33f",
        "pause",
        "lfence",
        "33:",
        ".endr",
        "add rsp, 256",
        "32:",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 34f",
        "mov ecx, {ia32_spec_ctrl}",
        "rdmsr",
        "mov [rsi + {guest_spec_ctrl}], eax",
        "mov [rsi + {guest_spec_ctrl} + 4], edx",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        // No later instruction runs, even speculatively, before hv's value is in place.
        "lfence",
        "34:",
        // The BHB-clearing sequence (Intel's Branch History Injection guidance, ID 824191,
        // listings 1 and 2), with its loop counts from `switch`.
        "cmp byte ptr [rsi + {clear_bhb}], 0",
        "je 39f",
        "mov ecx, [rsi + {bhb_outer}]",
        "call 42f",
        "jmp 39f",
        ".balign 64",
        "42:",
        "call 43f",
        "ret",
        ".balign 64",
        "43:",
        "mov eax, [rsi + {bhb_inner}]",
        "44:",
        "jmp 45f",
        "nop",
        "45:",
        "sub eax, 1",
        "jnz 44b",
        "sub ecx, 1",
        "jnz 42b",
        "ret",
        // The sequence's LFENCE, which every path runs: a skip above that the processor
        // mispredicted, of the RSB fill, the IA32_SPEC_CTRL switch, or the sequence, resolves
        // before hv's first return.
        "39:",
        "lfence",
        "xor eax, eax",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        guest_spec_ctrl = const offset_of!(VmxSwitch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(VmxSwitch, host_spec_ctrl),
        bhb_outer = const offset_of!(VmxSwitch, bhb_outer),
        bhb_inner = const offset_of!(VmxSwitch, bhb_inner),
        spec_ctrl = const offset_of!(VmxSwitch, spec_ctrl),
        fill_rsb = const offset_of!(VmxSwitch, fill_rsb),
        clear_bhb = const offset_of!(VmxSwitch, clear_bhb),
    );
}

/// The outcome that CF and ZF report after a VMX instruction.
fn vmx_status(cf: u8, zf: u8) -> Result<(), VmFail> {
    if cf != 0 {
        Err(VmFail::Invalid)
    } else if zf != 0 {
        Err(VmFail::Valid)
    } else {
        Ok(())
    }
}

/// Enters VMX root operation with the VMXON region at physical address `region` (§33.3 VMXON).
///
/// Modeled by `State::vmxon`.
///
/// # Safety
///
/// CR0 and CR4 hold values that VMX operation supports, CR4.VMXE included, and
/// IA32_FEATURE_CONTROL is locked with VMX enabled outside SMX. `region` is a 4-KByte frame that
/// starts with the VMCS revision identifier, and nothing else uses it until VMXOFF.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmxon(
    region: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.vmxon_after(post, c, region, r)]
            old(hw)@.vmxon_after(post, c, region, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmxon_after(final(hw)@, c, region, r),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that VMX operation can start and that the region is hv's.
    unsafe {
        asm!(
            "vmxon qword ptr [{region}]",
            "setc {cf}",
            "setz {zf}",
            region = in(reg) &region,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

/// Leaves VMX operation (§33.3 VMXOFF).
///
/// Modeled by `State::vmxoff`.
///
/// # Safety
///
/// The processor is in VMX root operation, and no VMCS that it may have cached is used again
/// without a VMCLEAR first.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmxoff(Tracked(hw): Tracked<&mut Hardware>, Ghost(c): Ghost<CpuId>) -> (r:
    Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.vmxoff_after(post, c, r)]
            old(hw)@.vmxoff_after(post, c, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmxoff_after(final(hw)@, c, r),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the processor is in VMX root operation.
    unsafe {
        asm!(
            "vmxoff",
            "setc {cf}",
            "setz {zf}",
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

/// Writes the VMCS at physical address `vmcs` back to its region, makes it inactive and not
/// current, and clears its launch state (§33.3 VMCLEAR).
///
/// Modeled by `State::vmclear`.
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs` is a 4-KByte frame that holds a VMCS of hv's,
/// or that hv prepares as one: it starts with the revision identifier. The VMCS is clear, or
/// active on this processor only, and no other processor uses the region meanwhile: VMCLEAR
/// writes back only this processor's copy of a VMCS, so a copy that another processor holds could
/// later overwrite the region (SDM Vol. 3C §27.11.1).
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmclear(
    vmcs: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.vmclear_after(post, c, vmcs, r)]
            old(hw)@.vmclear_after(post, c, vmcs, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmclear_after(final(hw)@, c, vmcs, r),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the frame is a VMCS region of hv's.
    unsafe {
        asm!(
            "vmclear qword ptr [{vmcs}]",
            "setc {cf}",
            "setz {zf}",
            vmcs = in(reg) &vmcs,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

/// Makes the VMCS at physical address `vmcs` current and active on this processor (§33.3
/// VMPTRLD).
///
/// Modeled by `State::vmptrld`.
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs` is a VMCS region of hv's that's clear, or
/// active on this processor only.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmptrld(
    vmcs: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.vmptrld_after(post, c, vmcs, r)]
            old(hw)@.vmptrld_after(post, c, vmcs, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmptrld_after(final(hw)@, c, vmcs, r),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the VMCS may become current here.
    unsafe {
        asm!(
            "vmptrld qword ptr [{vmcs}]",
            "setc {cf}",
            "setz {zf}",
            vmcs = in(reg) &vmcs,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

/// Reads the field with encoding `field` of the current VMCS (§33.3 VMREAD, Appendix B), and
/// shows that the read gave its value (`gave`).
///
/// Modeled by `State::vmread`.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn vmread(field: u32, Tracked(hw): Tracked<&mut Hardware>, Ghost(c): Ghost<CpuId>) -> (r:
    Result<u64, VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<u64, VmFail>|
            #![trigger old(hw)@.vmread_after(post, c, r)]
            old(hw)@.vmread_after(post, c, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmread_after(final(hw)@, c, r),
        r matches Ok(value) ==> gave(field, value),
    opens_invariants none
    no_unwind
{
    let (value, cf, zf): (u64, u8, u8);
    // SAFETY: VMREAD reads only the current VMCS, which no Rust memory aliases.
    unsafe {
        asm!(
            "vmread {value}, {field}",
            "setc {cf}",
            "setz {zf}",
            value = out(reg) value,
            field = in(reg) u64::from(field),
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nomem, nostack),
        );
    }
    vmx_status(cf, zf).map(|()| value)
}

/// Writes `value` to the field with encoding `field` of the current VMCS (§33.3 VMWRITE,
/// Appendix B), and shows that it did (`wrote`).
///
/// Modeled by `State::vmwrite`.
///
/// # Safety
///
/// The VMCS's host-state fields keep returning VM exits to hv's own state, and its controls and
/// guest-state fields keep every guest within what it may use: memory (EPT), ports and MSRs (the
/// bitmaps), and events.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmwrite(
    field: u32,
    value: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.vmwrite_after(post, c, field, value, r)]
            old(hw)@.vmwrite_after(post, c, field, value, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmwrite_after(final(hw)@, c, field, value, r),
        r is Ok ==> wrote(field, value),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the new field value is sound.
    unsafe {
        asm!(
            "vmwrite {field}, {value}",
            "setc {cf}",
            "setz {zf}",
            field = in(reg) u64::from(field),
            value = in(reg) value,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nomem, nostack),
        );
    }
    vmx_status(cf, zf)
}

/// The address that VM exits return to, which the host RIP field of every VMCS holds (§30.5), so
/// that `vmlaunch` and `vmresume` return at the guest's next VM exit.
#[verifier::external_body]
pub fn exit_rip() -> u64
    opens_invariants none
    no_unwind
{
    vm_exit as *const () as usize as u64
}

/// Launches the guest of the current VMCS, whose launch state is clear, with its general-purpose
/// registers from `gprs` (§33.3 VMLAUNCH), unless `gate` holds a value other than 0 (`vm_enter`;
/// `None` for no gate), and with the mitigations that `switch` turns on. Returns `Exited` at the
/// next VM exit, with the guest's registers saved in `gprs` and, with `switch.spec_ctrl`, its
/// IA32_SPEC_CTRL in `switch.guest_spec_ctrl`, `Gated` if the gate kept hv from entering, or the
/// failure of an entry that didn't happen. An entry that fails the checks on the guest state also
/// exits, with bit 31 of the exit reason set (§29.8).
///
/// Modeled by `State::vm_entry`, with `resume` false. The guest's run and the VM exit that it
/// returns at (`State::vmx_exit`) are steps of the hardware's own, which the next wrapper's
/// contract takes in (`State::env_then`).
///
/// # Safety
///
/// The current VMCS's host-state fields hold the processor's current state, with `exit_rip()` in
/// the host RIP field, so that the VM exit resumes hv; this wrapper sets the host RSP field. The
/// VMCS's controls and guest state keep the guest within what it may use. The processor supports
/// what `switch` turns on: IA32_SPEC_CTRL, which holds `switch.host_spec_ctrl` and accepts
/// `switch.guest_spec_ctrl`, for `spec_ctrl`, and IA32_FLUSH_CMD for `flush_l1d`.
///
/// `c` is this processor. As the entry happens (`State::vmx_vouched`): if the EPT that the VMCS
/// names is one of hv's children's (`Labels`), `child` is true; and if the VMCS's controls use MSR
/// bitmaps, the word of the bitmaps that holds the bit for the guest's writes of the x2APIC ICR
/// holds `icr`, in a frame of hv's guests' filters (`Labels`).
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmlaunch(
    gprs: &mut VmxGprs,
    gate: Option<&AtomicU32>,
    switch: &mut VmxSwitch,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
    Ghost(child): Ghost<bool>,
    Ghost(icr): Ghost<u64>,
) -> (r: Result<VmxEntry, VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<VmxEntry, VmFail>|
            #![trigger old(hw)@.vm_entry_after(post, c, false, child, icr, r)]
            old(hw)@.vm_entry_after(post, c, false, child, icr, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vm_entry_after(final(hw)@, c, false, child, icr, r),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the VMCS's host state returns to `vm_exit`, that its
    // guest state is sound, and that the processor supports what `switch` turns on; the trampoline
    // saves and restores hv's callee-saved registers and hv's IA32_SPEC_CTRL, and only reads the
    // gate, atomically.
    vmx_entry(unsafe { vm_enter(gprs, 0, gate.map_or(ptr::null(), ptr::from_ref), switch) })
}

/// Resumes the guest of the current VMCS, whose launch state is launched, as `vmlaunch` does
/// (§33.3 VMRESUME).
///
/// Modeled by `State::vm_entry`, with `resume` true, as for `vmlaunch`.
///
/// # Safety
///
/// As for `vmlaunch`.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmresume(
    gprs: &mut VmxGprs,
    gate: Option<&AtomicU32>,
    switch: &mut VmxSwitch,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
    Ghost(child): Ghost<bool>,
    Ghost(icr): Ghost<u64>,
) -> (r: Result<VmxEntry, VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<VmxEntry, VmFail>|
            #![trigger old(hw)@.vm_entry_after(post, c, true, child, icr, r)]
            old(hw)@.vm_entry_after(post, c, true, child, icr, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vm_entry_after(final(hw)@, c, true, child, icr, r),
    opens_invariants none
    no_unwind
{
    // SAFETY: as for `vmlaunch`.
    vmx_entry(unsafe { vm_enter(gprs, 1, gate.map_or(ptr::null(), ptr::from_ref), switch) })
}

/// What `vm_enter`'s result `r` reports.
fn vmx_entry(r: u64) -> Result<VmxEntry, VmFail> {
    match r {
        0 => Ok(VmxEntry::Exited),
        1 => Err(VmFail::Invalid),
        2 => Err(VmFail::Valid),
        _ => Ok(VmxEntry::Gated),
    }
}

/// Invalidates the translations derived from EPT that `kind` names, on this processor (§33.3
/// INVEPT); `eptp` is the EPT pointer of a single-context invalidation. It shows that it did
/// (`invept_ran`).
///
/// Modeled by `State::invept`.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn invept(
    kind: InveptType,
    eptp: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.invept_after(post, c, kind, eptp, r)]
            old(hw)@.invept_after(post, c, kind, eptp, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.invept_after(final(hw)@, c, kind, eptp, r),
        r is Ok ==> invept_ran(kind, eptp),
    opens_invariants none
    no_unwind
{
    let kind: u64 = match kind {
        InveptType::SingleContext => 1,
        InveptType::AllContext => 2,
    };
    let descriptor: [u64; 2] = [eptp, 0];
    let (cf, zf): (u8, u8);
    // SAFETY: INVEPT only drops cached translations, and it reads only the descriptor. Without
    // `readonly` or `nomem`, the compiler orders every memory access around it, such as the EPT
    // writes whose stale translations it drops.
    unsafe {
        asm!(
            "invept {kind}, xmmword ptr [{descriptor}]",
            "setc {cf}",
            "setz {zf}",
            kind = in(reg) kind,
            descriptor = in(reg) &descriptor,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

/// Invalidates the translations by VPID that `kind` names, on this processor (§33.3 INVVPID):
/// those under `vpid`, or at linear address `addr` under it. It shows that it did (`invvpid_ran`).
///
/// Modeled by `State::invvpid`.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn invvpid(
    kind: InvvpidType,
    vpid: u16,
    addr: u64,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
) -> (r: Result<(), VmFail>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: Result<(), VmFail>|
            #![trigger old(hw)@.invvpid_after(post, c, kind, vpid, addr, r)]
            old(hw)@.invvpid_after(post, c, kind, vpid, addr, r) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.invvpid_after(final(hw)@, c, kind, vpid, addr, r),
        r is Ok ==> invvpid_ran(kind, vpid, addr),
    opens_invariants none
    no_unwind
{
    let kind: u64 = match kind {
        InvvpidType::IndividualAddress => 0,
        InvvpidType::SingleContext => 1,
        InvvpidType::AllContext => 2,
        InvvpidType::SingleContextRetainingGlobals => 3,
    };
    let descriptor: [u64; 2] = [u64::from(vpid), addr];
    let (cf, zf): (u8, u8);
    // SAFETY: INVVPID only drops cached translations, and it reads only the descriptor. As for
    // INVEPT, the compiler orders every memory access around it.
    unsafe {
        asm!(
            "invvpid {kind}, xmmword ptr [{descriptor}]",
            "setc {cf}",
            "setz {zf}",
            kind = in(reg) kind,
            descriptor = in(reg) &descriptor,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    vmx_status(cf, zf)
}

// SVM (`svm`).
/// Runs the guest of the VMCB at physical address `vmcb` until its next #VMEXIT, unless the gate at
/// `gate` isn't 0 (a null `gate` is no gate), with the mitigations that `switch` turns on, and
/// with the self-kick at `kick`, if it isn't null. Returns 0 after the #VMEXIT and 1 for a gate
/// that isn't 0. It keeps `gprs`, `vmcb`, `host`, `switch`, and the selector for VERW in a frame
/// at RSP, which VMRUN saves in the host save area and #VMEXIT restores, with RAX, which holds
/// `vmcb` then; the other general-purpose registers come back with the guest's values. The labels
/// avoid the digits 0 and 1, which Intel syntax reads as binary in `1b`-style references.
///
/// With GIF clear (CLGI), NMIs, interrupts, INIT, and SMIs wait (§15.17, Table 15-10), so nothing
/// interrupts the trampoline from the gate's check to the end, and a kick that comes after the
/// check makes the guest exit as soon as VMRUN has entered it. In order, it:
/// - checks the gate, and doesn't enter if it isn't 0;
/// - with `kick`, kicks the CPU itself as another CPU would: it sets the CPU's kick flag, and if
///   the flag was clear, sends an NMI to the CPU's own x2APIC ID, which waits until VMRUN has
///   entered the guest. If it was set, a kick is in flight already, and its NMI does the same;
/// - with `switch.spec_ctrl`, loads the guest's IA32_SPEC_CTRL unless it's hv's: the MSR then
///   holds hv's value already, which the caller guarantees and every exit writes back. With
///   `switch.clear_divider`, it divides 0 by 1, which leaves no quotient of hv's in the divider for
///   the guest's first division to return (AMD's DIV0 erratum, CVE-2023-20588);
/// - with `switch.debugctl`, loads the guest's IA32_DEBUGCTL, `switch.guest_debugctl`: VMRUN and
///   #VMEXIT leave the MSR alone without LBR virtualization (§15.6, §15.23.1). Of hv's own
///   branches, only VERW's skip below runs with it before VMRUN;
/// - VMLOADs the guest's state from `vmcb`, loads the guest's general-purpose registers, and sets
///   RFLAGS.IF, which VMRUN saves as hv's: with V_INTR_MASKING, it lets physical interrupts make
///   the guest exit (§15.21.1), while GIF still holds them here;
/// - with `switch.verw`, runs VERW, last before VMRUN, on the selector with its table indicator
///   cleared, so that it reads hv's GDT rather than the guest's LDT.
///
/// After the #VMEXIT, which clears GIF, it saves the guest's registers in `gprs`, and, with
/// `switch.debugctl`, saves the guest's IA32_DEBUGCTL in `switch`, where a #DB in the guest may
/// have cleared BTF (§13.1.6.2), and loads hv's, 0, before any taken branch of hv's. It then clears
/// the guest's registers from the processor's, VMSAVEs the guest's state to `vmcb`, VMLOADs hv's
/// from `host`, and clears RFLAGS.IF. Then, before hv's first return or indirect branch, it saves
/// the guest's IA32_SPEC_CTRL in `switch` and loads hv's with `switch.spec_ctrl`, whatever the two
/// values are, runs IBPB with `switch.ibpb`, and fills the return stack buffer with 32 entries that
/// lead to speculation barriers with `switch.fill_rsb`. The fill comes last: a call that the guest
/// trained the processor to predict at an earlier step may leave an entry in the return address
/// predictor (SRSO), and AMD's IBPB keeps that predictor unless CPUID Fn8000_0008_EBX[30]
/// (IBPB_RET) says it clears it (APM Vol. 2 §3.2.9). After an IBPB that drops the predicted branch
/// types, no later step is predicted as a call from the guest's training, so the fill's entries are
/// the last before hv's return. Both paths, entered or gated, run an LFENCE, so that a check that
/// the processor mispredicted resolves before hv's return, then set GIF (STGI), which lets in what
/// waited: an SMI, which SMM handles in hv's context, an NMI, which hv's NMI handler takes, and an
/// INIT, which raises #SX, since hv's processors set VM_CR.R_INIT (`hv_svm::cpu::enable`), and so
/// stops hv. An interrupt waits on until hv sets RFLAGS.IF. An LFENCE serializes dispatch on AMD's
/// processors where CPUID Fn8000_0021_EAX[2] says so, or once DE_CFG's bit 1 is set, which the
/// mitigations' glue does before a CPU's first VMRUN.
///
/// Modeled by `State::svm_entry`, and the #VMEXIT that it returns at by `State::svm_exit`.
///
/// # Safety
///
/// As for its caller, `vmrun_guest`.
#[verifier::external]
// `#[unsafe(naked)]`, spelled so that verusfmt 0.7.4 can parse it.
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn svm_enter(
    gprs: *mut SvmGprs,
    vmcb: u64,
    host: u64,
    gate: *const AtomicU32,
    switch: *mut SvmSwitch,
    kick: *const Kick<'_>,
) -> u64 {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        // VERW takes its selector from memory, which the entry reads at RSP. It runs after the
        // VMLOAD of the guest's LDTR, so the selector's table indicator (bit 2) is cleared: VERW
        // reads only hv's GDT, never the guest's LDT through hv's page tables.
        "movzx eax, word ptr [r8 + {verw_selector}]",
        "and eax, {gdt_only}",
        "push rax",
        "push r8",
        "push rdx",
        "push rsi",
        "push rdi",
        "clgi",
        "test rcx, rcx",
        "jz 2f",
        "cmp dword ptr [rcx], 0",
        "jne 9f",
        "2:",
        "test r9, r9",
        "jz 3f",
        "mov rax, [r9 + {flag}]",
        "mov dl, 1",
        "xchg byte ptr [rax], dl",
        "test dl, dl",
        "jnz 3f",
        "mov edx, [r9 + {apic_id}]",
        "mov eax, {icr_nmi}",
        "mov ecx, {x2apic_icr}",
        "wrmsr",
        "3:",
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 4f",
        "mov rax, [rsi + {guest_spec_ctrl}]",
        "cmp rax, [rsi + {host_spec_ctrl}]",
        "je 4f",
        "mov rdx, rax",
        "shr rdx, 32",
        "mov ecx, {ia32_spec_ctrl}",
        "wrmsr",
        "4:",
        // No division follows this one before VMRUN.
        "cmp byte ptr [rsi + {clear_divider}], 0",
        "je 5f",
        "xor eax, eax",
        "xor edx, edx",
        "mov ecx, 1",
        "div ecx",
        "5:",
        // The guest's IA32_DEBUGCTL: of hv's branches, only VERW's skip runs with it.
        "cmp byte ptr [rsi + {debugctl}], 0",
        "je 25f",
        "mov eax, [rsi + {guest_debugctl}]",
        "mov edx, [rsi + {guest_debugctl} + 4]",
        "mov ecx, {ia32_debugctl}",
        "wrmsr",
        "25:",
        "mov rax, [rsp + 8]",
        "vmload rax",
        // ZF says whether to skip VERW: the loads and STI keep it. RDI, the pointer, goes last, and
        // RAX keeps `vmcb` for VMRUN.
        "cmp byte ptr [rsi + {verw}], 0",
        "mov rdi, [rsp]",
        "mov rcx, [rdi + 8]",
        "mov rdx, [rdi + 16]",
        "mov rbx, [rdi + 24]",
        "mov rbp, [rdi + 40]",
        "mov rsi, [rdi + 48]",
        "mov r8, [rdi + 64]",
        "mov r9, [rdi + 72]",
        "mov r10, [rdi + 80]",
        "mov r11, [rdi + 88]",
        "mov r12, [rdi + 96]",
        "mov r13, [rdi + 104]",
        "mov r14, [rdi + 112]",
        "mov r15, [rdi + 120]",
        "mov rdi, [rdi + 56]",
        "sti",
        "jz 6f",
        "verw word ptr [rsp + 32]",
        "6:",
        "vmrun rax",
        // #VMEXIT: GIF is clear, RAX and RSP are hv's again, and the other registers the guest's.
        "mov rax, [rsp]",
        "mov [rax + 8], rcx",
        "mov [rax + 16], rdx",
        "mov [rax + 24], rbx",
        "mov [rax + 40], rbp",
        "mov [rax + 48], rsi",
        "mov [rax + 56], rdi",
        "mov [rax + 64], r8",
        "mov [rax + 72], r9",
        "mov [rax + 80], r10",
        "mov [rax + 88], r11",
        "mov [rax + 96], r12",
        "mov [rax + 104], r13",
        "mov [rax + 112], r14",
        "mov [rax + 120], r15",
        // The guest's IA32_DEBUGCTL, then hv's, 0, before any taken branch of hv's: the guest's
        // RSI is in `gprs`. RDMSR leaves ECX for the WRMSR.
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {debugctl}], 0",
        "je 26f",
        "mov ecx, {ia32_debugctl}",
        "rdmsr",
        "mov [rsi + {guest_debugctl}], eax",
        "mov [rsi + {guest_debugctl} + 4], edx",
        "xor eax, eax",
        "xor edx, edx",
        "wrmsr",
        "26:",
        "xor ecx, ecx",
        "xor edx, edx",
        "xor ebx, ebx",
        "xor ebp, ebp",
        "xor esi, esi",
        "xor edi, edi",
        "xor r8d, r8d",
        "xor r9d, r9d",
        "xor r10d, r10d",
        "xor r11d, r11d",
        "xor r12d, r12d",
        "xor r13d, r13d",
        "xor r14d, r14d",
        "xor r15d, r15d",
        "mov rax, [rsp + 8]",
        "vmsave rax",
        "mov rax, [rsp + 16]",
        "vmload rax",
        "cli",
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 22f",
        "mov ecx, {ia32_spec_ctrl}",
        "rdmsr",
        "mov [rsi + {guest_spec_ctrl}], eax",
        "mov [rsi + {guest_spec_ctrl} + 4], edx",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        "22:",
        "cmp byte ptr [rsi + {ibpb}], 0",
        "je 23f",
        "mov ecx, {ia32_pred_cmd}",
        "mov eax, 1",
        "xor edx, edx",
        "wrmsr",
        "23:",
        // RSB stuffing, last, as the doc says: each call leaves an entry that leads a mispredicted
        // return to a speculation barrier.
        "cmp byte ptr [rsi + {fill_rsb}], 0",
        "je 7f",
        ".rept 32",
        "call 8f",
        "pause",
        "lfence",
        "8:",
        ".endr",
        "add rsp, 256",
        "7:",
        "xor ebx, ebx",
        // Both paths fence before they set GIF and return: a skip above that the processor
        // mispredicted resolves before hv's return.
        "24:",
        "lfence",
        "stgi",
        "mov eax, ebx",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        // The gate isn't 0: no entry, and nothing changed.
        "9:",
        "mov ebx, 1",
        "jmp 24b",
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        ia32_pred_cmd = const IA32_PRED_CMD,
        ia32_debugctl = const IA32_DEBUGCTL,
        x2apic_icr = const MSR_X2APIC_ICR,
        icr_nmi = const ICR_NMI,
        guest_spec_ctrl = const offset_of!(SvmSwitch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(SvmSwitch, host_spec_ctrl),
        guest_debugctl = const offset_of!(SvmSwitch, guest_debugctl),
        verw_selector = const offset_of!(SvmSwitch, verw_selector),
        gdt_only = const !SELECTOR_TI & 0xffff,
        spec_ctrl = const offset_of!(SvmSwitch, spec_ctrl),
        debugctl = const offset_of!(SvmSwitch, debugctl),
        clear_divider = const offset_of!(SvmSwitch, clear_divider),
        verw = const offset_of!(SvmSwitch, verw),
        fill_rsb = const offset_of!(SvmSwitch, fill_rsb),
        ibpb = const offset_of!(SvmSwitch, ibpb),
        flag = const offset_of!(Kick<'static>, flag),
        apic_id = const offset_of!(Kick<'static>, apic_id),
    );
}

/// Runs the guest of the VMCB at physical address `vmcb`, with its general-purpose registers from
/// `gprs` (§15.5), unless `gate` holds a value other than 0 (`None` for no gate), with the
/// mitigations that `switch` turns on, and kicking this CPU itself with `kick` (`None` for no
/// kick), as `svm_enter` describes. The names of both are restricted (docs/TRUSTED.md). Returns
/// `Gated` if the gate kept hv from entering, and otherwise `Exited` at the guest's next #VMEXIT
/// (§15.6), with:
/// - the guest's registers in `gprs`, but for RAX and RSP, which #VMEXIT saved in the VMCB;
/// - the state that VMLOAD and VMSAVE move (§15.5.2) saved in the VMCB, and hv's loaded back from
///   the VMCB at `host`;
/// - with `switch.spec_ctrl`, the guest's IA32_SPEC_CTRL in `switch.guest_spec_ctrl`;
/// - with `switch.debugctl`, the guest's IA32_DEBUGCTL in `switch.guest_debugctl`;
/// - IA32_DEBUGCTL at hv's value, 0, which it held before;
/// - RFLAGS.IF clear and GIF set, whatever GIF was on entry, since the trampoline sets it on both
///   paths.
///
/// A VMRUN that fails its consistency checks exits too, with the exit code VMEXIT_INVALID, and
/// the guest's registers in `gprs` as they were (§15.5.1). It may have rewritten the VMCB's
/// state-save area, as the SVM probe saw it change RIP, so the caller puts back the state from
/// before the entry (docs/architecture/svm-control-blocks.md, "Entry and exit").
///
/// Modeled by `State::svm_entry`. The guest's run and the #VMEXIT that it returns at
/// (`State::svm_exit`) are steps of the hardware's own, which the next wrapper's contract takes
/// in (`State::env_then`).
///
/// # Safety
///
/// - `c` is this CPU. EFER.SVME is set, VM_HSAVE_PA holds `hsave`, the physical address of this
///   CPU's host save area, and RFLAGS.IF is clear. Verified code writes VM_HSAVE_PA only with the
///   base of a host save area that the hardware owns (`write_hsave_pa`), so what this takes in
///   prose is that the MSR still holds the value that this CPU wrote there. GIF may be set, or
///   clear after the run path's `clgi`, which the trampoline's own CLGI then leaves as it is.
/// - `vmcb` is the 4-KByte-aligned physical address of a VMCB whose controls are `controls`
///   (`svm_controls`), as VMRUN reads them, and whose controls and state keep the guest within
///   what it may use, and which no other CPU uses until this returns. With `kick`, its controls
///   intercept NMIs. If they intercept SMIs, all of the guest's port I/O exits: with
///   an SMI pending that one of its I/O instructions raised, "the effect of executing STGI in the
///   hypervisor is undefined" (§15.22.3).
/// - `host` is the 4-KByte-aligned physical address of this CPU's host VMCB, which holds hv's
///   state as `vmsave` stored it on this CPU.
/// - The processor supports what `switch` turns on: IA32_SPEC_CTRL, which holds
///   `switch.host_spec_ctrl` and accepts `switch.guest_spec_ctrl`, for `spec_ctrl`, and
///   IA32_PRED_CMD for `ibpb`.
/// - IA32_DEBUGCTL holds 0, and, with `switch.debugctl`, accepts `switch.guest_debugctl`. The
///   VMCB's controls intercept the guest's writes to IA32_DEBUGCTL, which runs with the guest's
///   value only while the guest does.
/// - With `kick`, the local APIC is in x2APIC mode, `kick.apic_id` is its x2APIC ID, and
///   `kick.flag` is the CPU's kick flag.
/// - As VMRUN reads the VMCB (`State::svm_vouched`): if its nested root is one of hv's children's
///   (`Labels`), `child` is true; and the word of the MSR permission map that holds the bit for the
///   guest's writes of the x2APIC ICR holds `icr`, in a frame of hv's guests' filters (`Labels`).
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[allow(clippy::too_many_arguments, reason = "VMRUN's operands, and the token and its ghosts")]
pub(crate) unsafe fn vmrun_guest(
    gprs: &mut SvmGprs,
    vmcb: u64,
    host: u64,
    gate: Option<&AtomicU32>,
    switch: &mut SvmSwitch,
    kick: Option<&Kick<'_>>,
    Tracked(hw): Tracked<&mut Hardware>,
    Ghost(c): Ghost<CpuId>,
    Ghost(controls): Ghost<SvmControls>,
    Ghost(hsave): Ghost<PhysAddr>,
    Ghost(child): Ghost<bool>,
    Ghost(icr): Ghost<u64>,
) -> (r: SvmEntry)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State, r: SvmEntry| #[trigger]
            old(hw)@.svm_entry_after(post, c, vmcb, host, controls, hsave, child, icr, r)
                ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.svm_entry_after(final(hw)@, c, vmcb, host, controls, hsave, child, icr, r),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on with this CPU's host save area, that the
    // guest's VMCB is sound and that the guest gives the CPU back, that the host VMCB holds hv's
    // state, and that the processor supports what `switch` turns on; the trampoline saves and
    // restores hv's callee-saved registers, its state that VMLOAD and VMSAVE move, and its
    // IA32_SPEC_CTRL and IA32_DEBUGCTL, and it only reads the gate, atomically, and sets the kick
    // flag atomically.
    let r = unsafe {
        svm_enter(
            gprs,
            vmcb,
            host,
            gate.map_or(ptr::null(), ptr::from_ref),
            switch,
            kick.map_or(ptr::null(), ptr::from_ref),
        )
    };
    if r == 0 {
        SvmEntry::Exited
    } else {
        SvmEntry::Gated
    }
}

/// Stores the processor's state that VMLOAD loads in the VMCB at physical address `vmcb`
/// (§15.5.2): FS, GS, TR, and LDTR, with their hidden state, KernelGsBase, STAR, LSTAR, CSTAR,
/// SFMASK, and the SYSENTER MSRs. hv stores its own state in each CPU's host VMCB this way, for
/// the trampoline to load back after each #VMEXIT.
///
/// Modeled by `State::vmsave`.
///
/// # Safety
///
/// EFER.SVME is set, and `vmcb` is the 4-KByte-aligned physical address of a page that holds a
/// VMCB of hv's, or that hv prepares as one, which no other CPU uses meanwhile. VMSAVE writes only
/// those fields of its state-save area.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn vmsave(vmcb: u64, Tracked(hw): Tracked<&mut Hardware>, Ghost(c): Ghost<CpuId>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State|
            #![trigger old(hw)@.vmsave_after(post, c, vmcb)]
            old(hw)@.vmsave_after(post, c, vmcb) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.vmsave_after(final(hw)@, c, vmcb),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on and that the page is a VMCB of hv's, of which
    // VMSAVE writes only the fields above; the compiler orders memory accesses around it.
    unsafe {
        asm!("vmsave rax", in("rax") vmcb, options(nostack, preserves_flags));
    }
}

/// Clears the global interrupt flag (§15.17): NMIs, interrupts, INIT, and SMIs wait until VMRUN
/// enters a guest or STGI sets it again (Table 15-10). The run path clears it before it takes the
/// CPU's TLB flush request for its next VMRUN, so that no NMI can acknowledge a shootdown between
/// that take and VMRUN (docs/architecture/svm-events-and-paging.md, "T4's cache model over the
/// backends"). The trampoline's own CLGI then changes nothing, and its STGI sets the flag again on
/// every path.
///
/// Modeled by `State::clgi`.
///
/// # Safety
///
/// EFER.SVME is set, and the caller reaches `vmrun_guest` on every path from here, without waiting
/// for anything that an NMI, an interrupt, or an SMI would bring.
#[verifier::external_body]
#[verifier::atomic]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) unsafe fn clgi(Tracked(hw): Tracked<&mut Hardware>, Ghost(c): Ghost<CpuId>)
    requires
        old(hw).wf(),
        old(hw)@.inv(),
        forall|post: State|
            #![trigger old(hw)@.clgi_after(post, c)]
            old(hw)@.clgi_after(post, c) ==> post.inv(),
    ensures
        final(hw).wf(),
        old(hw)@.clgi_after(final(hw)@, c),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on and that the trampoline's STGI follows; the
    // compiler orders memory accesses around it, so the take that follows reads after it.
    unsafe {
        asm!("clgi", options(nostack, preserves_flags));
    }
}

// hvloader's handover to hv.
/// CR4.PGE, which keeps global translations across a load of CR3 (SDM Vol. 3A §5.10.2.4).
pub const CR4_PGE: u64 = 1 << 7;

/// Hands this processor over to hv, for hvloader, once boot services are gone: disables
/// interrupts, clears RFLAGS.DF, moves to the page tables at `page_tables`, and jumps to `entry`
/// with `boot_info` in RDI, on the stack that ends at `stack`, under a null return address. Loading
/// CR3 keeps the firmware's global translations, so it clears CR4.PGE first, which flushes them,
/// and then gives CR4 its value back.
///
/// Not modeled: hvloader runs it before hv starts, and [`boot`] describes the state that it leaves.
///
/// # Safety
///
/// The page tables at `page_tables` identity-map this code, the stack, and `boot_info`, and map
/// hv's entry point at `entry`. Nothing else runs on this processor.
#[verifier::external_body]
pub unsafe fn handoff(page_tables: u64, stack: u64, entry: u64, boot_info: u64) -> !
    opens_invariants none
    no_unwind
{
    let cr4 = read_cr4();
    // SAFETY: the caller guarantees that the new page tables map this code, the stack, BootInfo,
    // and hv's entry point, and that nothing else runs on this CPU.
    unsafe {
        asm!(
            "cli",
            "cld",
            "mov cr4, {flush}",
            "mov cr3, {page_tables}",
            "mov cr4, {cr4}",
            "mov rsp, {stack}",
            "push 0",
            "jmp {entry}",
            flush = in(reg) cr4 & !CR4_PGE,
            cr4 = in(reg) cr4,
            page_tables = in(reg) page_tables,
            stack = in(reg) stack,
            entry = in(reg) entry,
            in("rdi") boot_info,
            options(noreturn),
        )
    }
}

} // verus!

/// Defines hv's NMI entry, `hv_nmi_entry`, which hv's IDT gives NMIs. It saves the registers that
/// a call may clobber; loads hv's IA32_SPEC_CTRL from the CPU's entry of `values` (by its index,
/// the `u32` at offset `index` from its GS base), unless that is `none` or the processor holds it
/// already; clears the branch history with the CPU's loop counts in `bhb`, unless they're 0; calls
/// `handle` with the processor's frame; puts the interrupted IA32_SPEC_CTRL back; and returns with
/// `iretq`. hv invokes it once.
///
/// Modeled by `State::unchanged` for its RDMSR, and by `State::write_msr` for its WRMSRs, of
/// IA32_SPEC_CTRL, which the model doesn't track.
#[macro_export]
macro_rules! nmi_entry {
    (
        none = $none:expr,
        index = $index:expr,
        values = $values:path,
        bhb = $bhb:path,
        handle = $handle:path $(,)?
    ) => {
        ::core::arch::global_asm!(
            ".global hv_nmi_entry",
            "hv_nmi_entry:",
            // The processor aligned the stack to 16 bytes and pushed five quadwords; with the nine
            // registers that the call may clobber, and two more quadwords, the stack is aligned
            // again at the call. hv uses no SSE or x87 state, so nothing else needs saving.
            ".irp register, rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11",
            "push \\register",
            ".endr",
            // The lower of the two quadwords holds the IA32_SPEC_CTRL value to put back, if any.
            "sub rsp, 16",
            "mov qword ptr [rsp], {none}",
            // Before any return or indirect branch: the value of this CPU, by the index at the
            // start of its data, which its GS base points at.
            "mov eax, dword ptr gs:[{index}]",
            "lea rsi, [rip + {values}]",
            "mov rsi, qword ptr [rsi + rax * 8]",
            "cmp rsi, {none}",
            "je 2f",
            // Unless the interrupted code ran with hv's value, keep its value and load hv's.
            "mov ecx, {spec_ctrl}",
            "rdmsr",
            "shl rdx, 32",
            "or rax, rdx",
            "cmp rax, rsi",
            "je 2f",
            "mov qword ptr [rsp], rax",
            "mov eax, esi",
            "mov rdx, rsi",
            "shr rdx, 32",
            "wrmsr",
            // Nothing runs ahead of the decision, on either path, or of the write.
            "2:",
            "lfence",
            // The branch history that the interrupted code left, cleared on a CPU that clears it
            // after its exits, as the exit does (Intel's Branch History Injection guidance, ID
            // 824191, listings 1 and 2), with this CPU's loop counts: an NMI may come before the
            // exit's clear.
            "mov eax, dword ptr gs:[{index}]",
            "lea rsi, [rip + {bhb}]",
            "mov rsi, qword ptr [rsi + rax * 8]",
            "test rsi, rsi",
            "jz 9f",
            "mov rcx, rsi",
            "shr rcx, 32",
            "call 4f",
            "jmp 9f",
            ".balign 64",
            "4:",
            "call 5f",
            "ret",
            ".balign 64",
            "5:",
            "mov eax, esi",
            "6:",
            "jmp 7f",
            "nop",
            "7:",
            "sub eax, 1",
            "jnz 6b",
            "sub ecx, 1",
            "jnz 4b",
            "ret",
            // Both paths fence, so that nothing runs ahead of the decision on the history.
            "9:",
            "lfence",
            // The processor's frame, above the nine registers and the two quadwords, is the
            // handler's argument.
            "lea rdi, [rsp + 88]",
            "cld",
            "call {handle}",
            // The interrupted value goes back last, with only the registers and `iretq` left.
            "mov rax, qword ptr [rsp]",
            "cmp rax, {none}",
            "je 3f",
            "mov rdx, rax",
            "shr rdx, 32",
            "mov ecx, {spec_ctrl}",
            "wrmsr",
            "3:",
            "add rsp, 16",
            ".irp register, r11,r10,r9,r8,rdi,rsi,rdx,rcx,rax",
            "pop \\register",
            ".endr",
            "iretq",
            none = const $none as i64,
            index = const $index,
            values = sym $values,
            bhb = sym $bhb,
            spec_ctrl = const $crate::hardware::IA32_SPEC_CTRL,
            handle = sym $handle,
        );
    };
}

/// Defines hv's stubs for the root's accesses to the SMI command port (T2, #3123), with `smi` the
/// offset from the GS base of the CPU's word that says what its NMI handler is to do:
/// - `hv_smi_hold`, which the NMI handler of a CPU that another one holds calls: it puts the
///   registers that hv's NMI entry hasn't on the stack, clears every general-purpose register but
///   RSP, sets the word to `held`, waits until it changes or `stopping` is set, and takes the
///   registers back;
/// - `hv_smi_exception`, which hv's exception entry calls: on the CPU whose word is `access`, it
///   counts down from `spins`, as after an access, and on one that's held, it waits as
///   `hv_smi_hold` does;
/// - `hv_smi_out8` and the eleven like it, each of which makes one IN or OUT, at `port` or at the
///   one in DX, with the general-purpose registers and RFLAGS (at offset `rflags`) that it's given,
///   counts down from `spins`, and stores what the firmware's SMI handler left there.
///
/// hv invokes it once.
///
/// Modeled by `State::unchanged`, as port I/O is: the stubs give hv's registers and RFLAGS back.
#[macro_export]
macro_rules! smi_stubs {
    (
        smi = $smi:expr,
        held = $held:expr,
        access = $access:expr,
        stopping = $stopping:path,
        spins = $spins:expr,
        rflags = $rflags:expr,
        port = $port:expr $(,)?
    ) => {
        ::core::arch::global_asm!(
            // An SMI's handler may change every register but RSP, and the flags, so what waits for
            // one keeps nothing in a register, and looks twice before it goes on: a command's SMI
            // comes to each CPU at most once, so it can't come between both comparisons and their
            // jumps, and no other SMI changes a register or the flags.
            //
            // hv's NMI entry has RAX, RCX, RDX, RSI, RDI, and R8 to R11 on the stack by now, below
            // the processor's frame.
            ".global hv_smi_hold",
            "hv_smi_hold:",
            ".irp register, rbx,rbp,r12,r13,r14,r15",
            "push \\register",
            ".endr",
            "pushfq",
            ".irp register, eax,ebx,ecx,edx,esi,edi,ebp,r8d,r9d,r10d,r11d,r12d,r13d,r14d,r15d",
            "xor \\register, \\register",
            ".endr",
            "mov dword ptr gs:[{smi}], {held}",
            "call hv_smi_wait",
            "popfq",
            ".irp register, r15,r14,r13,r12,rbp,rbx",
            "pop \\register",
            ".endr",
            "ret",
            // hv's exception entry has every register on the stack by now. If this CPU makes the
            // access, it counts down as after one, and then `hv_smi_wait` returns at once, as on a
            // CPU that isn't held.
            ".global hv_smi_exception",
            "hv_smi_exception:",
            "cmp dword ptr gs:[{smi}], {access}",
            "je 2f",
            "cmp dword ptr gs:[{smi}], {access}",
            "jne hv_smi_wait",
            "2:",
            "push {spins}",
            "3:",
            "dec dword ptr [rsp]",
            "jns 3b",
            "dec dword ptr [rsp]",
            "jns 3b",
            "lea rsp, [rsp + 8]",
            // Waits while this CPU is held and hv isn't stopping.
            "hv_smi_wait:",
            "pause",
            "cmp dword ptr [rip + {stopping}], 0",
            "jne 4f",
            "cmp dword ptr gs:[{smi}], {held}",
            "je hv_smi_wait",
            "4:",
            "cmp dword ptr [rip + {stopping}], 0",
            "jne 5f",
            "cmp dword ptr gs:[{smi}], {held}",
            "je hv_smi_wait",
            "5:",
            "ret",
            // Each access's function calls `hv_smi_enter`, which puts hv's registers and RFLAGS on
            // the stack, with the address of the access's below them, and then the countdown, and
            // loads the access's. From there to the end of `hv_smi_leave`'s stores, hv finds
            // everything by RSP alone.
            "hv_smi_enter:",
            "pop rax",
            ".irp register, rbx,rbp,r12,r13,r14,r15",
            "push \\register",
            ".endr",
            "pushfq",
            "push rdi",
            "push {spins}",
            "push rax",
            "push qword ptr [rdi + {rflags}]",
            "popfq",
            "mov rax, qword ptr [rdi]",
            "mov rcx, qword ptr [rdi + 8]",
            "mov rdx, qword ptr [rdi + 16]",
            "mov rbx, qword ptr [rdi + 24]",
            "mov rbp, qword ptr [rdi + 40]",
            "mov rsi, qword ptr [rdi + 48]",
            "mov r8, qword ptr [rdi + 64]",
            "mov r9, qword ptr [rdi + 72]",
            "mov r10, qword ptr [rdi + 80]",
            "mov r11, qword ptr [rdi + 88]",
            "mov r12, qword ptr [rdi + 96]",
            "mov r13, qword ptr [rdi + 104]",
            "mov r14, qword ptr [rdi + 112]",
            "mov r15, qword ptr [rdi + 120]",
            "mov rdi, qword ptr [rdi + 56]",
            "ret",
            // The access is made. DEC, MOV, XCHG, LEA, and POP leave CF as the handler left it.
            "hv_smi_leave:",
            "6:",
            "dec dword ptr [rsp]",
            "jns 6b",
            "dec dword ptr [rsp]",
            "jns 6b",
            "lea rsp, [rsp + 8]",
            "xchg rdi, qword ptr [rsp]",
            "mov qword ptr [rdi], rax",
            "mov qword ptr [rdi + 8], rcx",
            "mov qword ptr [rdi + 16], rdx",
            "mov qword ptr [rdi + 24], rbx",
            "mov qword ptr [rdi + 40], rbp",
            "mov qword ptr [rdi + 48], rsi",
            "mov qword ptr [rdi + 64], r8",
            "mov qword ptr [rdi + 72], r9",
            "mov qword ptr [rdi + 80], r10",
            "mov qword ptr [rdi + 88], r11",
            "mov qword ptr [rdi + 96], r12",
            "mov qword ptr [rdi + 104], r13",
            "mov qword ptr [rdi + 112], r14",
            "mov qword ptr [rdi + 120], r15",
            "pop qword ptr [rdi + 56]",
            "pushfq",
            "pop qword ptr [rdi + {rflags}]",
            "popfq",
            ".irp register, r15,r14,r13,r12,rbp,rbx",
            "pop \\register",
            ".endr",
            "ret",
            ".macro smi_access name, access:vararg",
            ".global hv_smi_\\name",
            "hv_smi_\\name:",
            "call hv_smi_enter",
            "\\access",
            "jmp hv_smi_leave",
            ".endm",
            "smi_access out8, out {port}, al",
            "smi_access out16, out {port}, ax",
            "smi_access out32, out {port}, eax",
            "smi_access out8_dx, out dx, al",
            "smi_access out16_dx, out dx, ax",
            "smi_access out32_dx, out dx, eax",
            "smi_access in8, in al, {port}",
            "smi_access in16, in ax, {port}",
            "smi_access in32, in eax, {port}",
            "smi_access in8_dx, in al, dx",
            "smi_access in16_dx, in ax, dx",
            "smi_access in32_dx, in eax, dx",
            smi = const $smi,
            held = const $held,
            access = const $access,
            stopping = sym $stopping,
            spins = const $spins,
            rflags = const $rflags,
            port = const $port,
        );
    };
}

/// Defines the AP startup trampoline (SDM Vol. 3A §11.4.4, §12.8.5), from `hv_ap_trampoline` to
/// `hv_ap_trampoline_end`, in hv's read-only data, which hv copies to the start of a page below 1
/// MiB, with its parameters ([`hardware::ApParameters`]) at the end of the page, for a start-up
/// IPI to start an AP at. In real mode, the code loads the parameters' IDT and GDT, and enters
/// protected mode with their CR0 apart from paging, at `hv_ap_trampoline_32`; there it loads their
/// CR4, CR3, and IA32_EFER, enables paging, and so enters 64-bit mode, at `hv_ap_trampoline_64`,
/// where it moves to the AP's stack and calls its entry point. hv invokes it once.
///
/// Modeled by `State::ap_start`, a step of the hardware's own.
///
/// [`hardware::ApParameters`]: crate::hardware::ApParameters
#[macro_export]
macro_rules! ap_trampoline {
    () => {
        ::core::arch::global_asm!(
            ".pushsection .rodata.hv_ap_trampoline, \"a\"",
            ".global hv_ap_trampoline",
            "hv_ap_trampoline:",
            ".code16",
            "cli",
            "cld",
            // In real mode, CS's base is the page's address, which EBX keeps for protected mode.
            "mov ax, cs",
            "mov ds, ax",
            "movzx ebx, ax",
            "shl ebx, 4",
            "lidt [{idtr}]",
            "lgdt [{gdtr}]",
            // Protected mode, with the bootstrap processor's CR0 apart from paging.
            "mov eax, [{cr0}]",
            "btr eax, 31",
            "mov cr0, eax",
            "jmp fword ptr [{far32}]",
            ".code32",
            ".global hv_ap_trampoline_32",
            "hv_ap_trampoline_32:",
            "mov ax, {data}",
            "mov ds, ax",
            "mov es, ax",
            "mov ss, ax",
            // PAE, the PML4, and IA32_EFER.LME, then paging: IA-32e mode, still in a 32-bit
            // segment.
            "mov eax, [ebx + {cr4}]",
            "mov cr4, eax",
            "mov eax, [ebx + {cr3}]",
            "mov cr3, eax",
            "mov ecx, {efer_msr}",
            "mov eax, [ebx + {efer}]",
            "mov edx, [ebx + {efer} + 4]",
            "wrmsr",
            "mov eax, [ebx + {cr0}]",
            "mov cr0, eax",
            "jmp fword ptr [ebx + {far64}]",
            ".code64",
            ".global hv_ap_trampoline_64",
            "hv_ap_trampoline_64:",
            "lea rbx, [rip + hv_ap_trampoline]",
            "mov rsp, [rbx + {stack}]",
            "mov rdi, [rbx + {arg}]",
            "mov rsi, [rbx + {root}]",
            "xor ebp, ebp",
            "call qword ptr [rbx + {entry}]",
            "ud2",
            ".global hv_ap_trampoline_end",
            "hv_ap_trampoline_end:",
            ".popsection",
            idtr = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, idtr),
            gdtr = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, gdtr),
            cr0 = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, cr0),
            cr3 = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, cr3),
            cr4 = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, cr4),
            efer = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, efer),
            stack = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, stack),
            entry = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, entry),
            arg = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, arg),
            root = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, root),
            far32 = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, far32),
            far64 = const $crate::hardware::AP_PARAMETERS
                + ::core::mem::offset_of!($crate::hardware::ApParameters, far64),
            data = const $crate::hardware::AP_DATA,
            efer_msr = const $crate::hardware::MSR_EFER,
        );
    };
}
