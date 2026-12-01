//! VMX capability MSRs, VMX instructions, VMCS field encodings, and the VM entry/exit trampoline.

use core::arch::{asm, global_asm};
use core::fmt;

use crate::x86::{FIXUP_MAGIC, rdmsr_safe};

pub const VMX_MSRS: &[(u32, &str)] = &[
    (0x3a, "IA32_FEATURE_CONTROL"),
    (0x480, "IA32_VMX_BASIC"),
    (0x481, "IA32_VMX_PINBASED_CTLS"),
    (0x482, "IA32_VMX_PROCBASED_CTLS"),
    (0x483, "IA32_VMX_EXIT_CTLS"),
    (0x484, "IA32_VMX_ENTRY_CTLS"),
    (0x485, "IA32_VMX_MISC"),
    (0x486, "IA32_VMX_CR0_FIXED0"),
    (0x487, "IA32_VMX_CR0_FIXED1"),
    (0x488, "IA32_VMX_CR4_FIXED0"),
    (0x489, "IA32_VMX_CR4_FIXED1"),
    (0x48a, "IA32_VMX_VMCS_ENUM"),
    (0x48b, "IA32_VMX_PROCBASED_CTLS2"),
    (0x48c, "IA32_VMX_EPT_VPID_CAP"),
    (0x48d, "IA32_VMX_TRUE_PINBASED_CTLS"),
    (0x48e, "IA32_VMX_TRUE_PROCBASED_CTLS"),
    (0x48f, "IA32_VMX_TRUE_EXIT_CTLS"),
    (0x490, "IA32_VMX_TRUE_ENTRY_CTLS"),
    (0x491, "IA32_VMX_VMFUNC"),
    (0x492, "IA32_VMX_PROCBASED_CTLS3"),
    (0x493, "IA32_VMX_EXIT_CTLS2"),
];

pub mod pin {
    pub const EXT_INTR: u32 = 1 << 0;
    pub const NMI: u32 = 1 << 3;
    pub const PREEMPT_TIMER: u32 = 1 << 6;
    pub const NAMES: &[(u32, &str)] = &[
        (0, "ext-intr"),
        (3, "nmi"),
        (5, "virtual-nmi"),
        (6, "preempt-timer"),
        (7, "posted-intr"),
    ];
}

pub mod proc {
    pub const INTR_WINDOW: u32 = 1 << 2;
    pub const HLT: u32 = 1 << 7;
    pub const IO_BITMAPS: u32 = 1 << 25;
    pub const MSR_BITMAPS: u32 = 1 << 28;
    pub const SECONDARY: u32 = 1 << 31;
    pub const NAMES: &[(u32, &str)] = &[
        (2, "intr-window"),
        (3, "tsc-offset"),
        (7, "hlt"),
        (9, "invlpg"),
        (10, "mwait"),
        (11, "rdpmc"),
        (12, "rdtsc"),
        (15, "cr3-load"),
        (16, "cr3-store"),
        (17, "tertiary"),
        (19, "cr8-load"),
        (20, "cr8-store"),
        (21, "tpr-shadow"),
        (22, "nmi-window"),
        (23, "mov-dr"),
        (24, "uncond-io"),
        (25, "io-bitmaps"),
        (27, "mtf"),
        (28, "msr-bitmaps"),
        (29, "monitor"),
        (30, "pause"),
        (31, "secondary"),
    ];
}

pub mod proc2 {
    pub const EPT: u32 = 1 << 1;
    pub const VPID: u32 = 1 << 5;
    pub const UNRESTRICTED: u32 = 1 << 7;
    pub const NAMES: &[(u32, &str)] = &[
        (0, "virt-apic-access"),
        (1, "ept"),
        (2, "desc-table"),
        (3, "rdtscp"),
        (4, "virt-x2apic"),
        (5, "vpid"),
        (6, "wbinvd"),
        (7, "unrestricted"),
        (8, "apic-reg-virt"),
        (9, "virt-intr-delivery"),
        (10, "ple"),
        (11, "rdrand"),
        (12, "invpcid"),
        (13, "vmfunc"),
        (14, "vmcs-shadowing"),
        (15, "encls"),
        (16, "rdseed"),
        (17, "pml"),
        (18, "ept-ve"),
        (19, "pt-conceal"),
        (20, "xsaves"),
        (22, "mbec"),
        (23, "spp"),
        (24, "pt-gpa"),
        (25, "tsc-scaling"),
        (26, "umwait"),
        (27, "pconfig"),
        (28, "enclv"),
        (30, "bus-lock"),
        (31, "notify"),
    ];
}

pub mod exit {
    pub const HOST_64: u32 = 1 << 9;
    pub const ACK_INTR: u32 = 1 << 15;
    pub const SAVE_PAT: u32 = 1 << 18;
    pub const LOAD_PAT: u32 = 1 << 19;
    pub const SAVE_EFER: u32 = 1 << 20;
    pub const LOAD_EFER: u32 = 1 << 21;
    pub const NAMES: &[(u32, &str)] = &[
        (2, "save-debug"),
        (9, "host-64"),
        (12, "load-perf-global"),
        (15, "ack-intr"),
        (18, "save-pat"),
        (19, "load-pat"),
        (20, "save-efer"),
        (21, "load-efer"),
        (22, "save-preempt"),
        (23, "clear-bndcfgs"),
        (24, "pt-conceal"),
        (25, "clear-rtit"),
        (26, "clear-lbr"),
        (28, "load-cet"),
        (29, "load-pkrs"),
        (30, "save-perf-global"),
        (31, "secondary"),
    ];
}

pub mod entry {
    pub const IA32E: u32 = 1 << 9;
    pub const LOAD_PAT: u32 = 1 << 14;
    pub const LOAD_EFER: u32 = 1 << 15;
    pub const NAMES: &[(u32, &str)] = &[
        (2, "load-debug"),
        (9, "ia32e-guest"),
        (10, "smm"),
        (11, "dual-monitor-off"),
        (13, "load-perf-global"),
        (14, "load-pat"),
        (15, "load-efer"),
        (16, "load-bndcfgs"),
        (17, "pt-conceal"),
        (18, "load-rtit"),
        (20, "load-cet"),
        (21, "load-lbr"),
        (22, "load-pkrs"),
    ];
}

pub const EPT_VPID_NAMES: &[(u32, &str)] = &[
    (0, "ept-x-only"),
    (6, "ept-4level"),
    (7, "ept-5level"),
    (8, "ept-uc"),
    (14, "ept-wb"),
    (16, "ept-2m"),
    (17, "ept-1g"),
    (20, "invept"),
    (21, "ept-ad"),
    (22, "ept-adv-exit-info"),
    (23, "ept-sss"),
    (25, "invept-single"),
    (26, "invept-all"),
    (32, "invvpid"),
    (40, "invvpid-addr"),
    (41, "invvpid-single"),
    (42, "invvpid-all"),
    (43, "invvpid-single-globals"),
];

/// VMCS field encodings (Intel SDM Vol. 3, appendix B). Segment fields are `BASE + 2 * seg`.
pub mod f {
    pub const VPID: u32 = 0x0000;
    pub const GUEST_SEL: u32 = 0x0800;
    pub const HOST_ES_SEL: u32 = 0x0c00;
    pub const HOST_CS_SEL: u32 = 0x0c02;
    pub const HOST_SS_SEL: u32 = 0x0c04;
    pub const HOST_DS_SEL: u32 = 0x0c06;
    pub const HOST_FS_SEL: u32 = 0x0c08;
    pub const HOST_GS_SEL: u32 = 0x0c0a;
    pub const HOST_TR_SEL: u32 = 0x0c0c;
    pub const IO_BITMAP_A: u32 = 0x2000;
    pub const IO_BITMAP_B: u32 = 0x2002;
    pub const MSR_BITMAP: u32 = 0x2004;
    pub const TSC_OFFSET: u32 = 0x2010;
    pub const EPTP: u32 = 0x201a;
    pub const GUEST_PHYS_ADDR: u32 = 0x2400;
    pub const LINK_PTR: u32 = 0x2800;
    pub const GUEST_DEBUGCTL: u32 = 0x2802;
    pub const GUEST_PAT: u32 = 0x2804;
    pub const GUEST_EFER: u32 = 0x2806;
    pub const HOST_PAT: u32 = 0x2c00;
    pub const HOST_EFER: u32 = 0x2c02;
    pub const PIN: u32 = 0x4000;
    pub const PROC: u32 = 0x4002;
    pub const EXC_BITMAP: u32 = 0x4004;
    pub const PF_MASK: u32 = 0x4006;
    pub const PF_MATCH: u32 = 0x4008;
    pub const CR3_TARGET_COUNT: u32 = 0x400a;
    pub const EXIT: u32 = 0x400c;
    pub const EXIT_MSR_STORE_COUNT: u32 = 0x400e;
    pub const EXIT_MSR_LOAD_COUNT: u32 = 0x4010;
    pub const ENTRY: u32 = 0x4012;
    pub const ENTRY_MSR_LOAD_COUNT: u32 = 0x4014;
    pub const ENTRY_INTR_INFO: u32 = 0x4016;
    pub const PROC2: u32 = 0x401e;
    pub const INSN_ERROR: u32 = 0x4400;
    pub const EXIT_REASON: u32 = 0x4402;
    pub const EXIT_INTR_INFO: u32 = 0x4404;
    pub const IDT_VEC_INFO: u32 = 0x4408;
    pub const EXIT_INSN_LEN: u32 = 0x440c;
    pub const GUEST_LIMIT: u32 = 0x4800;
    pub const GUEST_GDTR_LIMIT: u32 = 0x4810;
    pub const GUEST_IDTR_LIMIT: u32 = 0x4812;
    pub const GUEST_AR: u32 = 0x4814;
    pub const GUEST_INTERRUPTIBILITY: u32 = 0x4824;
    pub const GUEST_ACTIVITY: u32 = 0x4826;
    pub const GUEST_SYSENTER_CS: u32 = 0x482a;
    pub const PREEMPT_TIMER: u32 = 0x482e;
    pub const HOST_SYSENTER_CS: u32 = 0x4c00;
    pub const CR0_MASK: u32 = 0x6000;
    pub const CR4_MASK: u32 = 0x6002;
    pub const CR0_SHADOW: u32 = 0x6004;
    pub const CR4_SHADOW: u32 = 0x6006;
    pub const EXIT_QUAL: u32 = 0x6400;
    pub const GUEST_CR0: u32 = 0x6800;
    pub const GUEST_CR3: u32 = 0x6802;
    pub const GUEST_CR4: u32 = 0x6804;
    pub const GUEST_BASE: u32 = 0x6806;
    pub const GUEST_GDTR_BASE: u32 = 0x6816;
    pub const GUEST_IDTR_BASE: u32 = 0x6818;
    pub const GUEST_DR7: u32 = 0x681a;
    pub const GUEST_RSP: u32 = 0x681c;
    pub const GUEST_RIP: u32 = 0x681e;
    pub const GUEST_RFLAGS: u32 = 0x6820;
    pub const GUEST_PENDING_DBG: u32 = 0x6822;
    pub const GUEST_SYSENTER_ESP: u32 = 0x6824;
    pub const GUEST_SYSENTER_EIP: u32 = 0x6826;
    pub const HOST_CR0: u32 = 0x6c00;
    pub const HOST_CR3: u32 = 0x6c02;
    pub const HOST_CR4: u32 = 0x6c04;
    pub const HOST_FS_BASE: u32 = 0x6c06;
    pub const HOST_GS_BASE: u32 = 0x6c08;
    pub const HOST_TR_BASE: u32 = 0x6c0a;
    pub const HOST_GDTR_BASE: u32 = 0x6c0c;
    pub const HOST_IDTR_BASE: u32 = 0x6c0e;
    pub const HOST_SYSENTER_ESP: u32 = 0x6c10;
    pub const HOST_SYSENTER_EIP: u32 = 0x6c12;
}

pub mod seg {
    pub const ES: u32 = 0;
    pub const CS: u32 = 1;
    pub const SS: u32 = 2;
    pub const DS: u32 = 3;
    pub const FS: u32 = 4;
    pub const GS: u32 = 5;
    pub const LDTR: u32 = 6;
    pub const TR: u32 = 7;
}

pub mod reason {
    pub const EXCEPTION_NMI: u32 = 0;
    pub const EXTERNAL_INTERRUPT: u32 = 1;
    pub const TRIPLE_FAULT: u32 = 2;
    pub const INIT: u32 = 3;
    pub const SIPI: u32 = 4;
    pub const INTR_WINDOW: u32 = 7;
    pub const CPUID: u32 = 10;
    pub const HLT: u32 = 12;
    pub const VMCALL: u32 = 18;
    pub const IO: u32 = 30;
    pub const RDMSR: u32 = 31;
    pub const WRMSR: u32 = 32;
    pub const EPT_VIOLATION: u32 = 48;
    pub const PREEMPT_TIMER: u32 = 52;
}

pub fn reason_name(r: u32) -> &'static str {
    match r {
        0 => "exception-or-nmi",
        1 => "external-interrupt",
        2 => "triple-fault",
        3 => "init",
        4 => "sipi",
        7 => "interrupt-window",
        8 => "nmi-window",
        10 => "cpuid",
        12 => "hlt",
        18 => "vmcall",
        28 => "cr-access",
        30 => "io",
        31 => "rdmsr",
        32 => "wrmsr",
        33 => "invalid-guest-state",
        34 => "msr-loading",
        41 => "machine-check",
        48 => "ept-violation",
        49 => "ept-misconfig",
        52 => "preemption-timer",
        55 => "xsetbv",
        _ => "other",
    }
}

#[derive(Clone, Copy, Default)]
pub struct Caps {
    pub basic: u64,
    pub pin: u64,
    pub proc: u64,
    pub exit: u64,
    pub entry: u64,
    pub misc: u64,
    pub cr0_fixed0: u64,
    pub cr0_fixed1: u64,
    pub cr4_fixed0: u64,
    pub cr4_fixed1: u64,
    pub proc2: u64,
    pub ept_vpid: u64,
}

impl Caps {
    pub fn read() -> Option<Self> {
        let basic = rdmsr_safe(0x480)?;
        let r = |msr| rdmsr_safe(msr).unwrap_or(0);
        let t = basic & (1 << 55) != 0;
        let proc = r(if t { 0x48e } else { 0x482 });
        let proc2 = if allowed(proc, proc::SECONDARY) {
            r(0x48b)
        } else {
            0
        };
        Some(Self {
            basic,
            pin: r(if t { 0x48d } else { 0x481 }),
            proc,
            exit: r(if t { 0x48f } else { 0x483 }),
            entry: r(if t { 0x490 } else { 0x484 }),
            misc: r(0x485),
            cr0_fixed0: r(0x486),
            cr0_fixed1: r(0x487),
            cr4_fixed0: r(0x488),
            cr4_fixed1: r(0x489),
            proc2,
            ept_vpid: if proc2 >> 32 != 0 { r(0x48c) } else { 0 },
        })
    }

    pub fn revision(&self) -> u32 {
        (self.basic & 0x7fff_ffff) as u32
    }

    pub fn ept_vpid_has(&self, bit: u32) -> bool {
        self.ept_vpid & (1 << bit) != 0
    }

    pub fn wait_for_sipi(&self) -> bool {
        self.misc & (1 << 8) != 0
    }

    pub fn preempt_rate(&self) -> u32 {
        (self.misc & 0x1f) as u32
    }
}

/// Whether a control may be 1, from a capability MSR (allowed-1 settings in bits 63:32).
pub fn allowed(ctl_msr: u64, bit_mask: u32) -> bool {
    (ctl_msr >> 32) as u32 & bit_mask == bit_mask
}

/// Applies a capability MSR's allowed-0 and allowed-1 settings to the wanted controls.
pub fn adjust(ctl_msr: u64, want: u32) -> u32 {
    (want | ctl_msr as u32) & (ctl_msr >> 32) as u32
}

/// Displays the names of the set bits of `value` that appear in `names`.
pub struct Bits(pub u64, pub &'static [(u32, &'static str)]);

impl fmt::Display for Bits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for &(bit, name) in self.1 {
            if self.0 & (1 << bit) != 0 {
                write!(f, "{}{}", if first { "" } else { " " }, name)?;
                first = false;
            }
        }
        if first {
            write!(f, "(none)")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub enum VmxError {
    Fault(u64),
    FailInvalid,
    FailValid(u64),
}

impl fmt::Display for VmxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fault(v) => write!(f, "fault vector {v}"),
            Self::FailInvalid => write!(f, "VMfailInvalid"),
            Self::FailValid(e) => write!(f, "VMfailValid error {e} ({})", insn_error_name(*e)),
        }
    }
}

fn insn_error_name(e: u64) -> &'static str {
    match e {
        2 => "VMCLEAR invalid address",
        4 => "VMLAUNCH non-clear VMCS",
        5 => "VMRESUME non-launched VMCS",
        7 => "entry with invalid control fields",
        8 => "entry with invalid host-state fields",
        9 => "VMPTRLD invalid address",
        11 => "VMPTRLD wrong revision",
        12 => "unsupported VMCS component",
        13 => "VMWRITE read-only component",
        15 => "VMXON in VMX root",
        26 => "entry with events blocked by MOV SS",
        28 => "invalid INVEPT/INVVPID operand",
        _ => "?",
    }
}

fn status(rflags: u64) -> Result<(), VmxError> {
    if rflags & 1 != 0 {
        Err(VmxError::FailInvalid)
    } else if rflags & (1 << 6) != 0 {
        Err(VmxError::FailValid(insn_error()))
    } else {
        Ok(())
    }
}

pub fn insn_error() -> u64 {
    let v: u64;
    // SAFETY: VMREAD of the instruction-error field; only called with a current VMCS.
    unsafe { asm!("vmread {v}, {f}", v = out(reg) v, f = in(reg) u64::from(f::INSN_ERROR)) };
    v
}

macro_rules! vmx_mem_insn {
    ($insn:literal, $pa:expr) => {{
        let pa: u64 = $pa;
        let tag: u64;
        let fl: u64;
        // SAFETY: callers uphold the VMX preconditions; a #UD/#GP resumes at label 2 through the
        // probe IDT with the vector in R11.
        unsafe {
            asm!(
                "lea r10, [rip + 2f]",
                "mov r11d, {magic}",
                concat!($insn, " qword ptr [{p}]"),
                "2:",
                "pushfq",
                "pop {fl}",
                magic = const FIXUP_MAGIC,
                p = in(reg) &raw const pa,
                fl = lateout(reg) fl,
                out("r10") _,
                out("r11") tag,
            );
        }
        if tag != FIXUP_MAGIC { Err(VmxError::Fault(tag)) } else { status(fl) }
    }};
}

pub fn vmxon(pa: u64) -> Result<(), VmxError> {
    vmx_mem_insn!("vmxon", pa)
}

pub fn vmclear(pa: u64) -> Result<(), VmxError> {
    vmx_mem_insn!("vmclear", pa)
}

pub fn vmptrld(pa: u64) -> Result<(), VmxError> {
    vmx_mem_insn!("vmptrld", pa)
}

pub fn vmxoff() -> Result<(), VmxError> {
    let fl: u64;
    // SAFETY: only called in VMX root operation.
    unsafe { asm!("vmxoff", "pushfq", "pop {}", out(reg) fl) };
    status(fl)
}

pub fn vmread(field: u32) -> Result<u64, VmxError> {
    let (v, fl): (u64, u64);
    // SAFETY: only called in VMX root operation with a current VMCS.
    unsafe {
        asm!("vmread {v}, {f}", "pushfq", "pop {fl}", v = out(reg) v, f = in(reg) u64::from(field), fl = out(reg) fl)
    };
    status(fl).map(|()| v)
}

pub fn vmwrite(field: u32, value: u64) -> Result<(), VmxError> {
    let fl: u64;
    // SAFETY: only called in VMX root operation with a current VMCS.
    unsafe {
        asm!("vmwrite {f}, {v}", "pushfq", "pop {fl}", f = in(reg) u64::from(field), v = in(reg) value, fl = out(reg) fl)
    };
    status(fl)
}

macro_rules! vmx_inv_insn {
    ($insn:literal, $ty:expr, $desc:expr) => {{
        let desc: [u64; 2] = $desc;
        let ty: u64 = $ty;
        let tag: u64;
        let fl: u64;
        // SAFETY: only called in VMX root operation; a #UD/#GP resumes at label 2.
        unsafe {
            asm!(
                "lea r10, [rip + 2f]",
                "mov r11d, {magic}",
                concat!($insn, " {t}, xmmword ptr [{d}]"),
                "2:",
                "pushfq",
                "pop {fl}",
                magic = const FIXUP_MAGIC,
                t = in(reg) ty,
                d = in(reg) &raw const desc,
                fl = lateout(reg) fl,
                out("r10") _,
                out("r11") tag,
            );
        }
        if tag != FIXUP_MAGIC { Err(VmxError::Fault(tag)) } else { status(fl) }
    }};
}

pub fn invept(ty: u64, eptp: u64) -> Result<(), VmxError> {
    vmx_inv_insn!("invept", ty, [eptp, 0])
}

pub fn invvpid(ty: u64, vpid: u16, addr: u64) -> Result<(), VmxError> {
    vmx_inv_insn!("invvpid", ty, [u64::from(vpid), addr])
}

/// Guest general-purpose registers saved and restored by the trampoline (RSP and RIP live in the
/// VMCS). The field offsets are hard-coded in the assembly below.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Regs {
    pub rax: u64,
    pub rbx: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub rsi: u64,
    pub rdi: u64,
    pub rbp: u64,
    pub unused_rsp: u64,
    pub r8: u64,
    pub r9: u64,
    pub r10: u64,
    pub r11: u64,
    pub r12: u64,
    pub r13: u64,
    pub r14: u64,
    pub r15: u64,
}

unsafe extern "sysv64" {
    /// Enters the guest with VMLAUNCH (`launched == 0`) or VMRESUME. Returns 0 after a VM exit,
    /// 1 on VMfailInvalid, and 2 on VMfailValid.
    fn vmx_enter(regs: *mut Regs, launched: u64) -> u64;
}

global_asm!(
    ".globl vmx_enter",
    "vmx_enter:",
    "    push rbp",
    "    push rbx",
    "    push r12",
    "    push r13",
    "    push r14",
    "    push r15",
    "    push rdi",
    "    mov rax, 0x6c14",
    "    vmwrite rax, rsp",
    "    lea rdx, [rip + vmx_exit_stub]",
    "    mov rax, 0x6c16",
    "    vmwrite rax, rdx",
    "    test rsi, rsi",
    "    mov rax, [rdi + 0x00]",
    "    mov rbx, [rdi + 0x08]",
    "    mov rcx, [rdi + 0x10]",
    "    mov rdx, [rdi + 0x18]",
    "    mov rsi, [rdi + 0x20]",
    "    mov rbp, [rdi + 0x30]",
    "    mov r8,  [rdi + 0x40]",
    "    mov r9,  [rdi + 0x48]",
    "    mov r10, [rdi + 0x50]",
    "    mov r11, [rdi + 0x58]",
    "    mov r12, [rdi + 0x60]",
    "    mov r13, [rdi + 0x68]",
    "    mov r14, [rdi + 0x70]",
    "    mov r15, [rdi + 0x78]",
    "    mov rdi, [rdi + 0x28]",
    "    jnz 1f",
    "    vmlaunch",
    "    jmp 2f",
    "1:  vmresume",
    "2:  mov eax, 1",
    "    jc 3f",
    "    mov eax, 2",
    "3:  add rsp, 8",
    "    pop r15",
    "    pop r14",
    "    pop r13",
    "    pop r12",
    "    pop rbx",
    "    pop rbp",
    "    ret",
    ".globl vmx_exit_stub",
    "vmx_exit_stub:",
    "    push rdi",
    "    mov rdi, [rsp + 8]",
    "    mov [rdi + 0x00], rax",
    "    mov [rdi + 0x08], rbx",
    "    mov [rdi + 0x10], rcx",
    "    mov [rdi + 0x18], rdx",
    "    mov [rdi + 0x20], rsi",
    "    mov [rdi + 0x30], rbp",
    "    mov [rdi + 0x40], r8",
    "    mov [rdi + 0x48], r9",
    "    mov [rdi + 0x50], r10",
    "    mov [rdi + 0x58], r11",
    "    mov [rdi + 0x60], r12",
    "    mov [rdi + 0x68], r13",
    "    mov [rdi + 0x70], r14",
    "    mov [rdi + 0x78], r15",
    "    pop rax",
    "    mov [rdi + 0x28], rax",
    "    add rsp, 8",
    "    pop r15",
    "    pop r14",
    "    pop r13",
    "    pop r12",
    "    pop rbx",
    "    pop rbp",
    "    xor eax, eax",
    "    ret",
);

#[derive(Clone, Copy, Default)]
pub struct Exit {
    pub reason: u32,
    pub qual: u64,
    pub intr_info: u32,
    pub idt_info: u32,
    pub len: u32,
    pub gpa: u64,
    pub rip: u64,
    pub activity: u32,
}

impl Exit {
    pub fn basic(&self) -> u32 {
        self.reason & 0xffff
    }

    pub fn entry_failed(&self) -> bool {
        self.reason & (1 << 31) != 0
    }

    fn read() -> Self {
        let r = |field| vmread(field).unwrap_or(u64::MAX);
        Self {
            reason: r(f::EXIT_REASON) as u32,
            qual: r(f::EXIT_QUAL),
            intr_info: r(f::EXIT_INTR_INFO) as u32,
            idt_info: r(f::IDT_VEC_INFO) as u32,
            len: r(f::EXIT_INSN_LEN) as u32,
            gpa: r(f::GUEST_PHYS_ADDR),
            rip: r(f::GUEST_RIP),
            activity: r(f::GUEST_ACTIVITY) as u32,
        }
    }
}

impl fmt::Display for Exit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "exit {}{} ({}) qual={:#x} intr={:#x} idt={:#x} gpa={:#x} rip={:#x} act={}",
            self.basic(),
            if self.entry_failed() {
                " [entry failure]"
            } else {
                ""
            },
            reason_name(self.basic()),
            self.qual,
            self.intr_info,
            self.idt_info,
            self.gpa,
            self.rip,
            self.activity
        )
    }
}

pub struct Vm {
    pub regs: Regs,
    pub launched: bool,
}

impl Vm {
    pub fn new(arg: u64) -> Self {
        Self {
            regs: Regs {
                rdi: arg,
                ..Regs::default()
            },
            launched: false,
        }
    }

    /// Enters the guest on the current VMCS and returns at the next VM exit.
    pub fn run(&mut self) -> Result<Exit, VmxError> {
        // SAFETY: the current VMCS holds valid host state that returns into `vmx_exit_stub`.
        match unsafe { vmx_enter(&mut self.regs, u64::from(self.launched)) } {
            0 => {
                let e = Exit::read();
                if !e.entry_failed() {
                    self.launched = true;
                }
                Ok(e)
            }
            1 => Err(VmxError::FailInvalid),
            _ => Err(VmxError::FailValid(insn_error())),
        }
    }

    /// Advances the guest past the instruction that caused `e`.
    pub fn skip(&self, e: &Exit) {
        let _ = vmwrite(f::GUEST_RIP, e.rip + u64::from(e.len));
    }
}
