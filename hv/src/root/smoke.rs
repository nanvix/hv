// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The test guest of the `root-smoke` scenario (feature `test-root`), which runs as the root until
//! the root kernel's loader does (`linux-direct-boot`): a real-mode program in a root page below
//! 1 MiB. The bootstrap processor's vCPU checks that its CPUID hides the hypervisor and VMX, and on
//! AMD's and Hygon's, SVM and physical-address bits past the NPT's, and shows hv's discovery
//! leaves, and loads XCR0 through XSETBV, which hv runs for it. It runs what else hv does on the
//! CPU for it: INVD, which hv runs as WBINVD; on
//! Intel's processors, a write of IA32_MISC_ENABLE's own value, which hv's MSR policy passes on
//! (AMD's have no such MSR); and, where the FADT lists PM1a's control register, a word read of it
//! and word and doubleword writes of what it read, with SLP_EN clear, which hv's port policy
//! forwards, and a request for S3, which the policy drops and hv logs. Then it starts every root AP
//! as Linux does, with INIT, INIT de-assert, SIPI, and SIPI to all but itself through the x2APIC
//! ICR, which hv emulates. Each AP's vCPU starts at the
//! program's page, notes its x2APIC ID, and switches to long mode as Linux's trampoline does:
//! protected mode, with CR0.CD set, as RESET leaves it, then CR4.PAE, IA32_EFER.LME, and CR0.PG,
//! under page tables that hv writes beside the program. hv emulates the CR0 writes that switch
//! modes. The vCPU then sets CR2 and the debug registers, which no VM transition switches, so hv
//! does in software; counts itself in; and halts in 64-bit mode with interrupts off, as Linux
//! leaves a CPU that it took offline. Once all have,
//! the bootstrap processor's vCPU sets a variable-range MTRR that the root doesn't use, UC over RAM
//! that it doesn't touch, reads it back, and clears it, while the APs' vCPUs run, and it writes
//! IA32_MTRR_DEF_TYPE's own value. It then turns the MTRRs off and on again, as Linux's
//! `cache_cpu_init()` does around their programming, and reads IA32_MTRR_DEF_TYPE back while
//! they're off, when every page of the root's NPT or EPT is uncacheable: under SVM, hv completes
//! that RDMSR, and the WRMSR that turns them on, with the bytes that it fetches through those
//! pages. Then it brings each AP back as Linux's CPU hotplug does, with
//! INIT, INIT de-assert, SIPI, and SIPI to the AP's x2APIC ID, now with the vector of the restart
//! page, the page below the program's. At each INIT, hv logs whether the AP's CPU runs with CR0.CD
//! set (`cache_mode`), which the AP's vCPU still has: it does under VMX, and doesn't under SVM.
//! Each AP's vCPU restarts in the restart page in real mode, checks that INIT
//! reset its registers, CR2 and the debug registers among them, and counts itself in again. Once
//! all have, the bootstrap processor's vCPU enters protected mode with an LMSW, which exits since
//! it sets PE, and which hv applies with MP and TS, as Linux's 32-bit trampoline does; reads CR0
//! back with all three; and checks that a second LMSW, which can't clear PE, leaves PE alone set.
//! On AMD's and Hygon's processors, the bootstrap processor's vCPU then runs T3's checks under SVM,
//! in 32-bit protected mode with an IDT that counts #UD and #GP: IA32_EFER reads SVME clear and
//! takes its own value back; IA32_XAPIC_DISABLE_STATUS shows the x2APIC locked, and IA32_APIC_BASE
//! refuses a write that would leave x2APIC mode; the TPR takes writes, which hv makes for the root
//! under another hypervisor but KVM, without #GP; TSC_RATIO raises #GP; SYSCFG's and HWCR's
//! writes are dropped; and the SVM instructions, VMMCALL aside, raise #UD. Once all have, the
//! bootstrap processor's vCPU ends the run through QEMU's isa-debug-exit with 0x20, or with 0x21 if
//! a check failed, once the first vCPU to find one has written its code and its CPU's APIC ID to
//! COM2, the root's console (docs/testing.md, "root-smoke's failures"). Where hv hides PCI
//! functions from the root, the AMD IOMMUs', it checks first that it can't reach them, and then
//! ends the run with a write that hv takes as a root failure, where hv reads back a hidden
//! function's register that the root wrote (`hiding`).

mod hiding;

use core::arch::global_asm;
use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_abi::discovery::SIGNATURE;
use hv_intrinsics::{cpu, msr};
use hv_mm::table::{FrameTable, Owner};
use hv_partition::root::cpuid::ADDRESS_BITS;
use hv_partition::root::msr::Vendor;
use hv_partition::root::mtrr::{CAP_VCNT, DEF_TYPE, MAX_VARIABLE, MTRRCAP, PHYSBASE0};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use super::Hiding;
use crate::backend::RootBackend;
use crate::log::{error, info};
use crate::percpu::{self, Role};
use crate::{memory, stop};

pub(super) use hiding::observe;

/// Where the program keeps its data in its page: the variable-range MTRR that it sets and clears,
/// as the MSR of its IA32_MTRR_PHYSBASEn (a doubleword, 0 if there's none to use) and the values
/// of that MSR and of IA32_MTRR_PHYSMASKn (quadwords); the GDTR of its GDT; the far pointers to its
/// 32-bit and 64-bit code; the CR3 of its page tables; the x2APIC IDs of the APs that started, as
/// a bitmap; the port of PM1a's control register (a word, 0 if the FADT lists none); the APs'
/// count at the start and at the restart (words); the count to wait for (a word); and the SIPI
/// vectors of the program's page and of the restart page (doublewords).
const MTRR: u64 = 0x780;
const MTRR_BASE: u64 = 0x788;
const MTRR_MASK: u64 = 0x790;
const GDTR: u64 = 0x7a0;
const FAR32: u64 = 0x7a8;
const FAR64: u64 = 0x7b0;
const CR3: u64 = 0x7b8;
const IDS: u64 = 0x7c0;
const PM1: u64 = 0x7e0;
const COUNT: u64 = 0x7f0;
const RESTARTED: u64 = 0x7f2;
const EXPECTED: u64 = 0x7f4;
const VECTOR: u64 = 0x7f8;
const RESTART: u64 = 0x7fc;

/// The byte by which hv tells the program the processor's vendor, beside PM1's port: 1 for AMD's
/// and Hygon's, where hv runs the root under SVM (hv-vp's `Enumerated::amd`), and 0 for Intel's,
/// where it runs under VMX.
const VENDOR: u64 = 0x7e2;

/// The word beside it that the first CPU to find a failed check claims, so that its report alone
/// reaches COM2 (`hv_root_smoke_report`).
const FAILED: u64 = 0x7e4;

/// The root's console, COM2, on which the first CPU to find a failed check says which check it was
/// and its APIC ID, before it ends the run with 0x21 (docs/testing.md, "root-smoke's failures").
const COM2: u16 = 0x2f8;

/// CPUID.0's vendor strings on AMD's processors, "AuthenticAMD", and on Hygon's, whose family 18h
/// is AMD's Zen, "HygonGenuine", in EBX, EDX, and ECX.
const AUTHENTIC_AMD: [u32; 3] = [0x6874_7541, 0x6974_6e65, 0x444d_4163];
const HYGON_GENUINE: [u32; 3] = [0x6f67_7948, 0x6e65_476e, 0x656e_6975];

/// Where T3's checks under SVM keep their data, above the program's: an IDT for vectors 0 to 13,
/// with gates for #UD and #GP only; its IDTR; the far pointer to the checks' code; the counts of
/// the #UDs and #GPs that the checks took (doublewords); and the checks' code itself, which hv
/// copies there, and the hiding checks' after it, whose data lies between (`hiding`). Their stack
/// grows down from the page's end, past `CHECKS_STACK` bytes of room.
const IDT: u64 = 0x800;
const IDTR: u64 = 0x880;
const FAR_CHECKS: u64 = 0x888;
const UDS: u64 = 0x890;
const GPS: u64 = 0x894;
const CHECKS_CODE: u64 = 0x900;
const CHECKS_STACK: u64 = 0x100;

/// QEMU's isa-debug-exit port, and the values with which the program ends the run there: 0x20 when
/// it passes, and 0x21 when a check fails.
const EXIT_PORT: u16 = 0xf4;
const PASS: u8 = 0x20;
const FAIL: u8 = 0x21;

/// The IDT's gates, vectors 0 to 13; #UD's and #GP's; and the second doubleword's type and access
/// bits of a present 32-bit interrupt gate at DPL 0 (SDM Vol. 3A §6.11).
const IDT_GATES: u64 = 14;
const UD_VECTOR: u64 = 6;
const GP_VECTOR: u64 = 13;
const INTERRUPT_GATE: u64 = 0x8e00;

/// The selectors of the GDT's 32-bit code, data, and 64-bit code segments.
const CODE32: u16 = 0x08;
const DATA: u16 = 0x10;
const CODE64: u16 = 0x18;

/// The frames below the restart page that hold the APs' page tables, a PML4, a PDPT, and a PD,
/// which identity-map the first GiB with 2 MiB pages.
const TABLES: u64 = 3;

/// The bits of the ID bitmap: an AP with a larger x2APIC ID fails the run.
const IDS_BITS: u32 = 256;

/// What an AP's vCPU leaves in EBX when it halts, and INIT clears.
const MARKER: u32 = 0x5a5a_5a5a;

/// Where the bootstrap processor's vCPU starts in the page. The APs' start at its first byte.
const BSP_ENTRY: u64 = 0x100;

/// The frames that a SIPI's vector can name, below the EBDA: the program's page is one of them.
const SIPI_FRAMES: u64 = 0xa0;

/// The RAM that the program's MTRR makes UC: the first MiB of 2 MiB of root RAM, aligned, which
/// the root's EPT may map with one large page, so that setting the MTRR splits it. `reserve` looks
/// for the 2 MiB from 16 MiB up to 1 GiB.
const RETYPED_SIZE: u64 = 1 << 20;
const RETYPED_SPAN: u64 = (2 << 20) / PAGE_SIZE;
const RETYPED_FIRST: u64 = (16 << 20) / PAGE_SIZE;
const RETYPED_LIMIT: u64 = (1 << 30) / PAGE_SIZE;

/// CPUID.01H:EDX\[12\]: the processor has MTRRs.
const CPUID_MTRR: u32 = 1 << 12;

/// IA32_MTRR_PHYSMASKn's valid bit.
const MTRR_VALID: u64 = 1 << 11;

global_asm!(
    // The report of a failed check, in 16-bit or 32-bit code, with the check's code in BL and the
    // line below at DS:(E)SI: COM2 gets the code and the APIC ID of the CPU that found it, as two
    // hex digits each where the line holds 1s, and then the run ends with 0x21.
    ".macro hv_root_smoke_report",
    "mov bp, bx",
    "mov eax, 1",
    "cpuid",
    "shr ebx, 24",
    "mov cx, bp",
    "mov ch, cl",
    "mov cl, bl",
    "mov dx, {com2} + 3",
    "mov al, 3",
    "out dx, al",
    "cld",
    "31:",
    "lodsb",
    "test al, al",
    "jz 34f",
    "cmp al, 1",
    "jne 32f",
    "rol cx, 4",
    "mov al, cl",
    "and al, 0xf",
    "add al, 0x30",
    "cmp al, 0x39",
    "jbe 32f",
    "add al, 7",
    "32:",
    "mov ah, al",
    "mov dx, {com2} + 5",
    "33:",
    "in al, dx",
    "test al, 0x20",
    "jz 33b",
    "mov al, ah",
    "mov dx, {com2}",
    "out dx, al",
    "jmp 31b",
    "34:",
    "mov al, {fail}",
    "out {exit}, al",
    ".endm",
    ".pushsection .rodata.hv_root_smoke, \"a\"",
    ".balign 256",
    ".global hv_root_smoke_start",
    "hv_root_smoke_start:",
    ".code16",
    // An AP's vCPU starts here: it notes its x2APIC ID and switches to protected mode, with CR0.CD
    // set, as RESET leaves it, keeping its page's address in EDI.
    "cli",
    "mov ax, cs",
    "mov ds, ax",
    "mov ecx, {x2apic_id}",
    "rdmsr",
    "cmp eax, {ids_bits}",
    "jae .Lsmoke_apic_id",
    "lock bts dword ptr [{ids}], eax",
    "xor edi, edi",
    "mov di, cs",
    "shl edi, 4",
    "lgdt [{gdtr}]",
    "mov eax, cr0",
    "or eax, {pe_cd}",
    "mov cr0, eax",
    "jmp fword ptr [{far32}]",
    "2:",
    "hlt",
    "jmp 2b",
    ".Lsmoke_apic_id:",
    "mov bl, 0x10",
    "jmp .Lroot_smoke_failed",
    // The bootstrap processor's vCPU starts here, at BSP_ENTRY.
    ".balign 256",
    "cli",
    "mov ax, cs",
    "mov ds, ax",
    "mov eax, 1",
    "cpuid",
    "test ecx, {hidden}",
    "jnz .Lsmoke_hidden",
    // Where CPUID enumerates XSAVE, it loads XCR0 with x87 and SSE state, through hv.
    "test ecx, {xsave}",
    "jz 1f",
    "mov eax, cr4",
    "or eax, {osxsave}",
    "mov cr4, eax",
    "xor ecx, ecx",
    "xor edx, edx",
    "mov eax, 3",
    "xsetbv",
    "1:",
    // On AMD's and Hygon's processors, CPUID hides SVM too (8000_0001H:ECX[2]), and shows no more
    // physical-address bits than the root's NPT maps (8000_0008H:EAX[7:0]).
    "cmp byte ptr [{vendor_flag}], 1",
    "jne 13f",
    "mov eax, 0x80000001",
    "cpuid",
    "test ecx, {svm}",
    "jnz .Lsmoke_svm",
    "mov eax, 0x80000008",
    "cpuid",
    "cmp al, {address_bits}",
    "ja .Lsmoke_width",
    "13:",
    "mov eax, {vendor}",
    "cpuid",
    "cmp ebx, {signature}",
    "jne .Lsmoke_signature",
    // INVD, then WBINVD, which hv doesn't intercept; IA32_MISC_ENABLE written back; PM1a's control
    // register read, then written back as a word and as a doubleword, with SLP_EN clear, and then a
    // request for S3.
    "invd",
    "wbinvd",
    // AMD's and Hygon's processors have no IA32_MISC_ENABLE, whose reads raise #GP there: the
    // program asks its own CPUID for the vendor (CPUID.0's EBX).
    "xor eax, eax",
    "cpuid",
    "cmp ebx, {amd}",
    "je 14f",
    "cmp ebx, {hygon}",
    "je 14f",
    "mov ecx, {misc_enable}",
    "rdmsr",
    "wrmsr",
    "14:",
    "mov dx, word ptr [{pm1}]",
    "test dx, dx",
    "jz 10f",
    "in ax, dx",
    "and ax, {awake}",
    "out dx, ax",
    "movzx eax, ax",
    "out dx, eax",
    // A request for S3 as QEMU's firmware types it, which hv drops: the machine stays on.
    "mov ax, {s3}",
    "out dx, ax",
    "10:",
    "mov ecx, {icr}",
    "xor edx, edx",
    "mov eax, {init}",
    "wrmsr",
    "mov eax, {deassert}",
    "wrmsr",
    "mov eax, dword ptr [{vector}]",
    "or eax, {startup}",
    "wrmsr",
    "wrmsr",
    "3:",
    "pause",
    "mov ax, word ptr [{expected}]",
    "cmp word ptr [{count}], ax",
    "jne 3b",
    // With the APs' vCPUs running, it sets a variable-range MTRR that it doesn't use, UC over RAM
    // that it doesn't touch, reads it back, and clears it again; and it writes
    // IA32_MTRR_DEF_TYPE's own value.
    "mov ecx, dword ptr [{mtrr}]",
    "test ecx, ecx",
    "jz 11f",
    "mov eax, dword ptr [{mtrr_base}]",
    "mov edx, dword ptr [{mtrr_base} + 4]",
    "wrmsr",
    "inc ecx",
    "mov eax, dword ptr [{mtrr_mask}]",
    "mov edx, dword ptr [{mtrr_mask} + 4]",
    "wrmsr",
    "rdmsr",
    "cmp eax, dword ptr [{mtrr_mask}]",
    "jne .Lsmoke_mtrr",
    "cmp edx, dword ptr [{mtrr_mask} + 4]",
    "jne .Lsmoke_mtrr",
    "xor eax, eax",
    "xor edx, edx",
    "wrmsr",
    "dec ecx",
    "wrmsr",
    "11:",
    "mov ecx, {def_type}",
    "rdmsr",
    "wrmsr",
    // Then it turns the MTRRs off as Linux's mtrr_disable() does, which leaves every page of the
    // root's tables uncacheable, reads IA32_MTRR_DEF_TYPE back, and turns them on again with the
    // value that it read first.
    "mov esi, eax",
    "mov edi, edx",
    "and eax, {mtrrs_off}",
    "mov ebx, eax",
    "wrmsr",
    "rdmsr",
    "cmp eax, ebx",
    "jne .Lsmoke_mtrrs_off",
    "mov eax, esi",
    "mov edx, edi",
    "wrmsr",
    // Then it brings each AP back as Linux's CPU hotplug does, at the restart page: INIT, INIT
    // de-assert, SIPI, and SIPI to the AP's x2APIC ID, in EDX.
    "mov ecx, {icr}",
    "xor esi, esi",
    "7:",
    "bt dword ptr [{ids}], esi",
    "jnc 8f",
    "mov edx, esi",
    "mov eax, {init_one}",
    "wrmsr",
    "mov eax, {deassert_one}",
    "wrmsr",
    "mov eax, dword ptr [{restart}]",
    "or eax, {startup_one}",
    "wrmsr",
    "wrmsr",
    "8:",
    "inc esi",
    "cmp esi, {ids_bits}",
    "jb 7b",
    "9:",
    "pause",
    "mov ax, word ptr [{expected}]",
    "cmp word ptr [{restarted}], ax",
    "jne 9b",
    // Then it enters protected mode as Linux's 32-bit trampoline does, with an LMSW, which exits
    // since it sets PE, and which sets MP and TS besides: MOV from CR0 reads the four back. An
    // LMSW that clears them leaves PE set, since LMSW can't clear it: SMSW reads PE alone. It
    // keeps its real-mode segments, which it doesn't load again.
    "mov ax, {lmsw_set}",
    "lmsw ax",
    "mov eax, cr0",
    "and eax, 0xf",
    "cmp eax, {lmsw_set}",
    "jne .Lsmoke_lmsw",
    "xor ax, ax",
    "lmsw ax",
    "smsw ax",
    "and ax, 0xf",
    "cmp ax, 1",
    "jne .Lsmoke_lmsw_pe",
    // On AMD's and Hygon's processors, T3's checks under SVM end the run, in 32-bit protected mode
    // with the program's GDT and the checks' IDT, keeping the page's address in EDI.
    "cmp byte ptr [{vendor_flag}], 1",
    "jne 12f",
    "xor edi, edi",
    "mov di, cs",
    "shl edi, 4",
    "lgdt [{gdtr}]",
    "lidt [{idtr}]",
    "mov eax, cr0",
    "or eax, 1",
    "mov cr0, eax",
    "jmp fword ptr [{far_checks}]",
    "12:",
    "mov al, {pass}",
    "out {exit}, al",
    "5:",
    "hlt",
    "jmp 5b",
    // A failed check loads its code into BL (docs/testing.md, "root-smoke's failures"). The first
    // CPU to fail reports it, and any other halts.
    ".Lsmoke_hidden:",
    "mov bl, 0x20",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_svm:",
    "mov bl, 0x21",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_width:",
    "mov bl, 0x27",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_signature:",
    "mov bl, 0x22",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_mtrr:",
    "mov bl, 0x23",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_mtrrs_off:",
    "mov bl, 0x24",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_lmsw:",
    "mov bl, 0x25",
    "jmp .Lroot_smoke_failed",
    ".Lsmoke_lmsw_pe:",
    "mov bl, 0x26",
    // The restart page's checks jump here too, a page above their own, with DS at this page.
    ".Lroot_smoke_failed:",
    "lock bts word ptr [{failed}], 0",
    "jc 5b",
    "lea si, [.Lroot_smoke_line_at]",
    "hv_root_smoke_report",
    "jmp 5b",
    ".Lroot_smoke_line:",
    // The 1s are bytes of their own: the trust report can't read `\001\001`, which in a macro's
    // body could paste two of its arguments together.
    ".ascii \"root-smoke: check 0x\"",
    ".byte 1, 1",
    ".ascii \" failed on APIC ID 0x\"",
    ".byte 1, 1, 0x0a, 0",
    // Their offsets in the program's page.
    ".set .Lroot_smoke_failed_at, .Lroot_smoke_failed - hv_root_smoke_start",
    ".set .Lroot_smoke_line_at, .Lroot_smoke_line - hv_root_smoke_start",
    // An AP's vCPU continues here in 32-bit protected mode, with flat segments: it loads the page
    // tables, then sets CR4.PAE, IA32_EFER.LME, and CR0.PG, which activates IA-32e mode.
    ".code32",
    ".global hv_root_smoke_code32",
    "hv_root_smoke_code32:",
    "mov ax, {data}",
    "mov ds, ax",
    "mov es, ax",
    "mov ss, ax",
    "mov eax, [edi + {cr3}]",
    "mov cr3, eax",
    "mov eax, cr4",
    "or eax, 1 << 5",
    "mov cr4, eax",
    "mov ecx, 0xc0000080",
    "rdmsr",
    "or eax, 1 << 8",
    "wrmsr",
    "mov eax, cr0",
    "or eax, 1 << 31",
    "mov cr0, eax",
    "jmp fword ptr [edi + {far64}]",
    // And here in 64-bit mode: it sets CR2 and the debug registers, which INIT resets, with no
    // breakpoint enabled; counts itself in; and halts with interrupts off, with the marker in EBX.
    ".code64",
    ".global hv_root_smoke_code64",
    "hv_root_smoke_code64:",
    "mov edi, edi",
    "mov eax, {marker}",
    "mov cr2, rax",
    "mov dr0, rax",
    "mov dr1, rax",
    "mov dr2, rax",
    "mov dr3, rax",
    "mov eax, {dr6_set}",
    "mov dr6, rax",
    "mov eax, {dr7_set}",
    "mov dr7, rax",
    "mov ebx, {marker}",
    "lock inc word ptr [rdi + {count}]",
    "2:",
    "hlt",
    "jmp 2b",
    // The GDT: 32-bit code, data, and 64-bit code.
    ".balign 8",
    ".global hv_root_smoke_gdt",
    "hv_root_smoke_gdt:",
    ".quad 0",
    ".quad 0x00cf9b000000ffff",
    ".quad 0x00cf93000000ffff",
    ".quad 0x00af9b000000ffff",
    ".global hv_root_smoke_end",
    "hv_root_smoke_end:",
    ".code16",
    // An AP's vCPU restarts here, in the restart page: it checks that INIT cleared EBX, left the
    // processor's signature in EDX, cleared CR2 and DR0 to DR3, and reset DR6 and DR7; counts
    // itself in again, in the program's page above; and halts.
    ".global hv_root_smoke_restart_start",
    "hv_root_smoke_restart_start:",
    "cli",
    "test ebx, ebx",
    "jnz .Lsmoke_ebx",
    "mov esi, edx",
    "mov eax, 1",
    "cpuid",
    "cmp eax, esi",
    "jne .Lsmoke_edx",
    "mov eax, cr2",
    "test eax, eax",
    "jnz .Lsmoke_cr2",
    "mov eax, dr0",
    "mov ecx, dr1",
    "or eax, ecx",
    "mov ecx, dr2",
    "or eax, ecx",
    "mov ecx, dr3",
    "or eax, ecx",
    "jnz .Lsmoke_dr0_dr3",
    "mov eax, dr6",
    "cmp eax, {dr6_init}",
    "jne .Lsmoke_dr6",
    "mov eax, dr7",
    "cmp eax, {dr7_init}",
    "jne .Lsmoke_dr7",
    "mov ax, cs",
    "add ax, {page}",
    "mov ds, ax",
    "lock inc word ptr [{restarted}]",
    "2:",
    "hlt",
    "jmp 2b",
    // A failed check loads its code into BL, and the program's page above reports it.
    ".Lsmoke_ebx:",
    "mov bl, 0x30",
    "jmp 4f",
    ".Lsmoke_edx:",
    "mov bl, 0x31",
    "jmp 4f",
    ".Lsmoke_cr2:",
    "mov bl, 0x32",
    "jmp 4f",
    ".Lsmoke_dr0_dr3:",
    "mov bl, 0x33",
    "jmp 4f",
    ".Lsmoke_dr6:",
    "mov bl, 0x34",
    "jmp 4f",
    ".Lsmoke_dr7:",
    "mov bl, 0x35",
    "4:",
    "mov ax, cs",
    "add ax, {page}",
    "mov ds, ax",
    "lea ax, [{page_bytes} + .Lroot_smoke_failed_at]",
    "jmp ax",
    ".global hv_root_smoke_restart_end",
    "hv_root_smoke_restart_end:",
    // T3's checks under SVM, which hv copies to CHECKS_CODE: the bootstrap processor's vCPU runs
    // them last, in 32-bit protected mode with flat segments and the page's address in EDI.
    ".code32",
    ".balign 16",
    ".global hv_root_smoke_checks_start",
    "hv_root_smoke_checks_start:",
    "mov ax, {data}",
    "mov ds, ax",
    "mov es, ax",
    "mov ss, ax",
    "lea esp, [edi + {page_bytes}]",
    // IA32_EFER reads SVME clear, since hv owns it, and takes its own value back.
    "mov ecx, {efer}",
    "rdmsr",
    "test eax, {svme}",
    "jnz .Lsmoke_svme",
    "wrmsr",
    // The x2APIC is locked, and IA32_APIC_BASE refuses a write that would leave x2APIC mode.
    "mov ecx, {xapic_disable_status}",
    "rdmsr",
    "test eax, 1",
    "jz .Lsmoke_x2apic_lock",
    // The TPR takes a write of Linux's value, and then of its own, without #GP: hv makes the root's
    // TPR writes for it on AMD's processors under another hypervisor but KVM, and the root makes
    // them natively elsewhere. The check doesn't read the TPR back: under WHPX the root reads a
    // TPR that hv's writes don't reach.
    "mov ecx, {tpr}",
    "rdmsr",
    "mov esi, eax",
    "mov eax, {tpr_class}",
    "xor edx, edx",
    "wrmsr",
    "mov eax, esi",
    "wrmsr",
    // No access so far faulted, IA32_APIC_BASE's read included, and each that follows raises
    // exactly one #GP: the counts are checked after each, so that an unexpected fault can't stand
    // in for a missing one.
    "mov ecx, {apic_base}",
    "rdmsr",
    "cmp dword ptr [edi + {gps}], 0",
    "jne .Lsmoke_apic_base_read",
    "and eax, {no_extd}",
    "wrmsr",
    "cmp dword ptr [edi + {gps}], 1",
    "jne .Lsmoke_apic_base_write",
    // TSC_RATIO, which hv seals, raises #GP on a read and on a write.
    "mov ecx, {tsc_ratio}",
    "rdmsr",
    "cmp dword ptr [edi + {gps}], 2",
    "jne .Lsmoke_tsc_ratio_read",
    "wrmsr",
    "cmp dword ptr [edi + {gps}], 3",
    "jne .Lsmoke_tsc_ratio_write",
    // SYSCFG's and HWCR's writes are dropped.
    "mov ecx, {syscfg}",
    "mov ebx, {syscfg_bit}",
    "call 5f",
    "mov ecx, {hwcr}",
    "mov ebx, {hwcr_bit}",
    "call 5f",
    // The SVM instructions raise #UD: VMRUN, VMLOAD, VMSAVE, STGI, CLGI, SKINIT, INVLPGA, and
    // INVLPGB, through hv's intercepts, or the processor's own #UD where it lacks INVLPGB, which the
    // root's CPUID hides either way. No #UD came before them.
    "cmp dword ptr [edi + {uds}], 0",
    "jne .Lsmoke_early_ud",
    ".byte 0x0f, 0x01, 0xd8",
    ".byte 0x0f, 0x01, 0xda",
    ".byte 0x0f, 0x01, 0xdb",
    ".byte 0x0f, 0x01, 0xdc",
    ".byte 0x0f, 0x01, 0xdd",
    ".byte 0x0f, 0x01, 0xde",
    ".byte 0x0f, 0x01, 0xdf",
    ".byte 0x0f, 0x01, 0xfe",
    "cmp dword ptr [edi + {uds}], 8",
    "jne .Lsmoke_svm_ud",
    // Where hv hides PCI functions, the hiding checks come next, and they end the run.
    "mov eax, dword ptr [edi + {hiding}]",
    "test eax, eax",
    "jz 3f",
    "jmp eax",
    "3:",
    "mov al, {pass}",
    "out {exit}, al",
    "2:",
    "hlt",
    "jmp 2b",
    // A failed check loads its code into BL, and the BSP, the one CPU that runs, reports it.
    ".Lsmoke_svme:",
    "mov bl, 0x40",
    "jmp 4f",
    ".Lsmoke_x2apic_lock:",
    "mov bl, 0x41",
    "jmp 4f",
    ".Lsmoke_apic_base_read:",
    "mov bl, 0x42",
    "jmp 4f",
    ".Lsmoke_apic_base_write:",
    "mov bl, 0x43",
    "jmp 4f",
    ".Lsmoke_tsc_ratio_read:",
    "mov bl, 0x44",
    "jmp 4f",
    ".Lsmoke_tsc_ratio_write:",
    "mov bl, 0x45",
    "jmp 4f",
    ".Lsmoke_early_ud:",
    "mov bl, 0x48",
    "jmp 4f",
    ".Lsmoke_svm_ud:",
    "mov bl, 0x49",
    "4:",
    "lock bts word ptr [edi + {failed}], 0",
    "jc 2b",
    "lea esi, [edi + .Lroot_smoke_line_at]",
    "hv_root_smoke_report",
    "jmp 2b",
    // A write to MSR ECX that hv drops. The read raises #GP where the processor lacks the MSR,
    // which hv reads for the root. A write of what it read, with EBX's bits flipped, raises none,
    // and where the read raised none either, the MSR reads back unchanged.
    "5:",
    "mov esi, dword ptr [edi + {gps}]",
    "xor eax, eax",
    "xor edx, edx",
    "rdmsr",
    "mov ebp, dword ptr [edi + {gps}]",
    "push edx",
    "push eax",
    "xor eax, ebx",
    "wrmsr",
    "cmp dword ptr [edi + {gps}], ebp",
    "jne 6f",
    "cmp ebp, esi",
    "jne 7f",
    "rdmsr",
    "cmp eax, dword ptr [esp]",
    "jne 6f",
    "cmp edx, dword ptr [esp + 4]",
    "jne 6f",
    "7:",
    "add esp, 8",
    "ret",
    "6:",
    "add esp, 12",
    "mov bl, 0x46",
    "cmp ecx, {syscfg}",
    "je 4b",
    "mov bl, 0x47",
    "jmp 4b",
    // #UD: counted, and the 3-byte SVM instruction skipped.
    ".global hv_root_smoke_ud",
    "hv_root_smoke_ud:",
    "inc dword ptr [edi + {uds}]",
    "add dword ptr [esp], 3",
    "iretd",
    // #GP: counted, its error code dropped, and the 2-byte RDMSR or WRMSR skipped.
    ".global hv_root_smoke_gp",
    "hv_root_smoke_gp:",
    "inc dword ptr [edi + {gps}]",
    "add esp, 4",
    "add dword ptr [esp], 2",
    "iretd",
    ".global hv_root_smoke_checks_end",
    "hv_root_smoke_checks_end:",
    ".code64",
    ".popsection",
    idtr = const IDTR,
    far_checks = const FAR_CHECKS,
    uds = const UDS,
    gps = const GPS,
    hiding = const hiding::ENTRY,
    page_bytes = const PAGE_SIZE,
    efer = const 0xc000_0080u32,
    // IA32_EFER's SVME (bit 12).
    svme = const 1u32 << 12,
    xapic_disable_status = const 0xbd,
    apic_base = const 0x1b,
    // IA32_APIC_BASE's bits but EXTD (bit 10), the x2APIC enable.
    no_extd = const !(1u32 << 10),
    tsc_ratio = const 0xc000_0104u32,
    syscfg = const 0xc001_0010u32,
    // SYSCFG's MtrrFixDramModEn (bit 19), and HWCR's IRPerfEn (bit 30), which hv-spec doesn't pin.
    syscfg_bit = const 1u32 << 19,
    hwcr = const 0xc001_0015u32,
    hwcr_bit = const 1u32 << 30,
    count = const COUNT,
    restarted = const RESTARTED,
    expected = const EXPECTED,
    vector = const VECTOR,
    restart = const RESTART,
    ids = const IDS,
    ids_bits = const IDS_BITS,
    marker = const MARKER,
    // DR6 with B0 set, and DR7 with the reserved bit 10 and LE and GE but no breakpoint enabled;
    // and both as INIT leaves them (SDM Vol. 3A Table 12-1).
    dr6_set = const 0xffff_0ff1u32,
    dr7_set = const 0x700u32,
    dr6_init = const 0xffff_0ff0u32,
    dr7_init = const 0x400u32,
    // CR0's PE, MP, and TS, which the bootstrap processor's LMSW sets.
    lmsw_set = const 0xbu32,
    // CR0's PE and CD, which an AP's first CR0 write sets.
    pe_cd = const (1u32 << 30) | 1,
    gdtr = const GDTR,
    far32 = const FAR32,
    far64 = const FAR64,
    cr3 = const CR3,
    data = const DATA,
    // The segment of a real-mode page.
    page = const PAGE_SIZE >> 4,
    // CPUID.01H:ECX's hypervisor (bit 31) and VMX (bit 5) bits, which hv hides.
    hidden = const (1u32 << 31) | (1 << 5),
    // CPUID.01H:ECX's XSAVE (bit 26), and CR4.OSXSAVE.
    xsave = const 1u32 << 26,
    osxsave = const 1u32 << 18,
    vendor = const hv_abi::discovery::LEAF_VENDOR,
    vendor_flag = const VENDOR,
    svm = const 1u32 << 2,
    address_bits = const ADDRESS_BITS,
    signature = const SIGNATURE[0],
    misc_enable = const 0x1a0,
    amd = const AUTHENTIC_AMD[0],
    hygon = const HYGON_GENUINE[0],
    pm1 = const PM1,
    mtrr = const MTRR,
    mtrr_base = const MTRR_BASE,
    mtrr_mask = const MTRR_MASK,
    def_type = const DEF_TYPE,
    // IA32_MTRR_DEF_TYPE's bits but E (bit 11), FE (bit 10), and the default type (bits 7:0),
    // which Linux's mtrr_disable() clears to turn the MTRRs off.
    mtrrs_off = const !0xcffu32,
    // PM1 control's bits but SLP_EN (bit 13).
    awake = const !(1u16 << 13),
    // SLP_EN with sleep type 1 (bits 12:10), S3's on QEMU, where S5's is 0.
    s3 = const (1u16 << 13) | (1 << 10),
    x2apic_id = const 0x802,
    // The x2APIC's TPR, and the task priority that the checks give it, Linux's: every vector but 0
    // to 31.
    tpr = const 0x808,
    tpr_class = const 0x10,
    icr = const 0x830,
    // Linux's INIT, INIT de-assert, and STARTUP, to all but the sender (ICR bits 19:18).
    init = const 0xc_c500,
    deassert = const 0xc_8500,
    startup = const 0xc_0600,
    // The same to the APIC whose ID the ICR's upper half names, as Linux brings a CPU back.
    init_one = const 0xc500,
    deassert_one = const 0x8500,
    startup_one = const 0x600,
    exit = const EXIT_PORT,
    pass = const PASS,
    fail = const FAIL,
    failed = const FAILED,
    com2 = const COM2,
);

unsafe extern "C" {
    /// The program, its 32-bit and 64-bit code and GDT within it, and the code of its restart
    /// page, from the assembly above.
    static hv_root_smoke_start: u8;
    static hv_root_smoke_code32: u8;
    static hv_root_smoke_code64: u8;
    static hv_root_smoke_gdt: u8;
    static hv_root_smoke_end: u8;
    static hv_root_smoke_restart_start: u8;
    static hv_root_smoke_restart_end: u8;
    /// T3's checks under SVM, and their #UD and #GP handlers within them.
    static hv_root_smoke_checks_start: u8;
    static hv_root_smoke_checks_end: u8;
    static hv_root_smoke_ud: u8;
    static hv_root_smoke_gp: u8;
}

/// The frame of the program's page (`reserve`). The restart page is the frame below it, and the
/// page tables are the `TABLES` frames below that.
static PAGE: AtomicU64 = AtomicU64::new(0);

/// The first frame of the 2 MiB of root RAM that the program's MTRR retypes (`reserve`), or 0 if
/// there's none.
static RETYPED: AtomicU64 = AtomicU64::new(0);

/// Picks the program's page in hv's frame `table` at boot: the highest root frame that a SIPI can
/// name, above the real-mode interrupt vectors, whose frames below, the restart page and the page
/// tables, are root RAM too. Also picks the RAM that the program's MTRR retypes, and keeps segment
/// 0's ECAM frame for bus 0 from what hv hides from the root, `hiding`, for the hiding checks.
pub fn reserve(table: &FrameTable, hiding: Hiding) {
    hiding::keep(hiding.ecam);
    let frames = table.frames().min(SIPI_FRAMES);
    let first = TABLES + 2;
    match (first..frames)
        .rev()
        .find(|&f| (0..first).all(|i| table.owner(f - i) == Owner::Root))
    {
        Some(frame) => PAGE.store(frame, Ordering::Relaxed),
        None => stop::fatal(|| error!("root-smoke: no {first} root pages below 1 MiB")),
    }
    let end = table.frames().min(RETYPED_LIMIT);
    if let Some(frame) = (RETYPED_FIRST..=end.saturating_sub(RETYPED_SPAN))
        .step_by(RETYPED_SPAN as usize)
        .find(|&f| (f..f + RETYPED_SPAN).all(|g| table.owner(g) == Owner::Root))
    {
        RETYPED.store(frame, Ordering::Relaxed);
    }
}

/// The variable-range MTRR that the program sets and clears, as the MSR of its
/// IA32_MTRR_PHYSBASEn and the values for it and for its IA32_MTRR_PHYSMASKn: UC over the first
/// MiB of the RAM that `reserve` picked, in the last of the root's pairs that's unused. The mask has
/// the address bits that the root's CPUID shows under backend `K`, as Linux's masks have. None if
/// the processor has no MTRRs, every pair is in use, or `reserve` found no RAM.
fn mtrr_pair<K: RootBackend>() -> Option<(u32, u64, u64)> {
    let frame = RETYPED.load(Ordering::Relaxed);
    if frame == 0 || cpu::cpuid(1, 0).edx & CPUID_MTRR == 0 {
        return None;
    }
    // SAFETY: CPUID enumerates the MTRRs, and reading them has no side effect.
    let cap = unsafe { msr::read(MTRRCAP) };
    let count = (cap & CAP_VCNT).min(MAX_VARIABLE) as u32;
    // SAFETY: as above, for the pairs that IA32_MTRRCAP enumerates. The root's MTRRs are still
    // this processor's, since the root hasn't run yet.
    let pair = (0..count)
        .rev()
        .find(|i| unsafe { msr::read(PHYSBASE0 + 2 * i + 1) } & MTRR_VALID == 0)?;
    let maxphyaddr = cpu::cpuid(0x8000_0008, 0).eax & 0xff;
    let width = match K::VENDOR {
        Vendor::Amd => maxphyaddr.min(ADDRESS_BITS),
        Vendor::Intel => maxphyaddr,
    };
    let mask = ((1u64 << width) - 1) & !(RETYPED_SIZE - 1) | MTRR_VALID;
    Some((PHYSBASE0 + 2 * pair, frame * PAGE_SIZE, mask))
}

/// Writes the program into its page, with the APs' GDTR, far pointers, and page tables, the port
/// of PM1a's control register, the processor's vendor, the MTRR that it sets, the number of root
/// APs to wait for, and the hiding checks for the PCI functions that the root's port policy hides,
/// and the restart code into the restart page. Then starts the bootstrap processor's vCPU, whose
/// control block under backend `K` is `block`, in the program's page, in real mode.
pub fn start<K: RootBackend>(block: &mut K::Block) {
    let frame = PAGE.load(Ordering::Relaxed);
    let base = frame * PAGE_SIZE;
    let restart = base - PAGE_SIZE;
    let start = &raw const hv_root_smoke_start;
    let len = &raw const hv_root_smoke_end as usize - start as usize;
    if len as u64 > MTRR {
        stop::fatal(|| error!("root-smoke: the program overlaps its data"));
    }
    let offset = |label: *const u8| label as u64 - start as u64;
    let restart_start = &raw const hv_root_smoke_restart_start;
    let restart_len = &raw const hv_root_smoke_restart_end as usize - restart_start as usize;
    let checks = &raw const hv_root_smoke_checks_start;
    let checks_len = &raw const hv_root_smoke_checks_end as usize - checks as usize;
    if CHECKS_CODE + checks_len as u64 > PAGE_SIZE - CHECKS_STACK {
        stop::fatal(|| error!("root-smoke: the SVM checks overlap their stack"));
    }
    let code = |label: *const u8| base + CHECKS_CODE + (label as u64 - checks as u64);
    let aps = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.index != 0 && cpu.role == Role::Root)
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
        .count();
    let io = super::shared::<K>().map(|record| record.facts.io);
    let pm1 = io.and_then(|io| io.pm1a).map_or(0, |pm1| pm1.port);
    let hidden = io.map_or(&[][..], |io| io.hidden);
    let mtrr = mtrr_pair::<K>();
    let id = cpu::cpuid(0, 0);
    let vendor = [id.ebx, id.edx, id.ecx];
    let amd = vendor == AUTHENTIC_AMD || vendor == HYGON_GENUINE;
    // SAFETY: the pages are root RAM, which the root doesn't run in yet and hv's direct map maps,
    // and the program ends below its data.
    unsafe {
        ptr::copy_nonoverlapping(restart_start, memory::virt(restart), restart_len);
        let pml4 = identity_map(restart - TABLES * PAGE_SIZE);
        let page = memory::virt(base);
        ptr::copy_nonoverlapping(start, page, len);
        let gdt = base + offset(&raw const hv_root_smoke_gdt);
        write(page, GDTR, 4 * 8 - 1, 2);
        write(page, GDTR + 2, gdt, 4);
        write(
            page,
            FAR32,
            base + offset(&raw const hv_root_smoke_code32),
            4,
        );
        write(page, FAR32 + 4, CODE32.into(), 2);
        write(
            page,
            FAR64,
            base + offset(&raw const hv_root_smoke_code64),
            4,
        );
        write(page, FAR64 + 4, CODE64.into(), 2);
        write(page, CR3, pml4, 4);
        ptr::write_bytes(page.add(IDS as usize), 0, IDS_BITS as usize / 8);
        write(page, PM1, pm1.into(), 2);
        write(page, VENDOR, amd.into(), 1);
        write(page, FAILED, 0, 2);
        let (msr, value, mask) = mtrr.unwrap_or((0, 0, 0));
        write(page, MTRR, msr.into(), 4);
        write(page, MTRR_BASE, value, 8);
        write(page, MTRR_MASK, mask, 8);
        write(page, COUNT, 0, 2);
        write(page, RESTARTED, 0, 2);
        write(page, EXPECTED, aps as u64, 2);
        write(page, VECTOR, frame, 4);
        write(page, RESTART, frame - 1, 4);
        // T3's checks under SVM: their code, the IDT's gates for #UD and #GP, its IDTR, the far
        // pointer to the code, and the counts.
        ptr::copy_nonoverlapping(checks, page.add(CHECKS_CODE as usize), checks_len);
        ptr::write_bytes(page.add(IDT as usize), 0, (IDT_GATES * 8) as usize);
        write(
            page,
            IDT + 8 * UD_VECTOR,
            gate(code(&raw const hv_root_smoke_ud)),
            8,
        );
        write(
            page,
            IDT + 8 * GP_VECTOR,
            gate(code(&raw const hv_root_smoke_gp)),
            8,
        );
        write(page, IDTR, IDT_GATES * 8 - 1, 2);
        write(page, IDTR + 2, base + IDT, 4);
        write(page, FAR_CHECKS, code(checks), 4);
        write(page, FAR_CHECKS + 4, CODE32.into(), 2);
        write(page, UDS, 0, 4);
        write(page, GPS, 0, 4);
    }
    block.set_reg(Reg::Selector(Segment::Cs), frame << 8);
    block.set_reg(Reg::Base(Segment::Cs), base);
    block.set_reg(Reg::Rip, BSP_ENTRY);
    info!("root-smoke: the program at {base:#x} waits for {aps} APs");
    info!("root-smoke: the restart page at {restart:#x}");
    match mtrr {
        Some((msr, value, _)) => info!("root-smoke: MTRR {msr:#x} retypes {value:#x}"),
        None => info!("root-smoke: no MTRR to set"),
    }
    // SAFETY: as above, and the hiding checks follow T3's.
    unsafe {
        hiding::place(
            memory::virt(base),
            base,
            CHECKS_CODE + checks_len as u64,
            hidden,
        )
    };
}

/// Logs whether the CPU of root vCPU `index`, an AP's, runs with CR0.CD set, as the vCPU's INIT
/// arrives: the vCPU switched to protected mode with CD set, through a CR0 write that exits to
/// hv's run loop. Under VMX, the loop gives the CPU's CR0 the root's CD (`cache_disable`), so it's
/// set; under SVM, hv's CR0.CD stays clear (`RootBackend::COPIES_CACHE_DISABLE`).
pub fn cache_mode(index: usize) {
    let state = if hv_intrinsics::cr::read_cr0() & super::CR0_CD != 0 {
        "set"
    } else {
        "clear"
    };
    info!("root-smoke: root vCPU {index}'s CPU runs with CR0.CD {state}");
}

/// The 32-bit interrupt gate to `offset`, below 4 GiB, in the GDT's 32-bit code segment.
fn gate(offset: u64) -> u64 {
    (offset & 0xffff) | u64::from(CODE32) << 16 | INTERRUPT_GATE << 32 | (offset >> 16) << 48
}

/// Writes the `size` low bytes of `value` at `offset` in the page at `page`.
///
/// # Safety
///
/// The page is writable, and the bytes lie in it.
unsafe fn write(page: *mut u8, offset: u64, value: u64, size: usize) {
    // SAFETY: as the caller guarantees.
    unsafe {
        let bytes = value.to_le_bytes();
        ptr::copy_nonoverlapping(bytes.as_ptr(), page.add(offset as usize), size);
    }
}

/// Writes page tables that identity-map the first GiB with 2 MiB pages, a PD, a PDPT, and a PML4,
/// into the three frames from `low`, and returns the PML4's address.
///
/// # Safety
///
/// The frames are root RAM, which the root doesn't run in yet and hv's direct map maps.
unsafe fn identity_map(low: u64) -> u64 {
    let (pd, pdpt, pml4) = (low, low + PAGE_SIZE, low + 2 * PAGE_SIZE);
    // SAFETY: as the caller guarantees.
    unsafe {
        for table in [pd, pdpt, pml4] {
            ptr::write_bytes(memory::virt(table), 0, PAGE_SIZE as usize);
        }
        let entries = memory::virt(pd).cast::<u64>();
        for i in 0..512 {
            // Present, writable, and 2 MiB.
            entries.add(i).write((i as u64) << 21 | 0x83);
        }
        memory::virt(pdpt).cast::<u64>().write(pd | 0x3);
        memory::virt(pml4).cast::<u64>().write(pdpt | 0x3);
    }
    pml4
}
