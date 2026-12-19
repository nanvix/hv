// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! root-smoke's checks that the root can't reach the PCI functions that hv hides from it, the AMD
//! IOMMUs' (docs/architecture/boot.md, "AMD-Vi first"), which the bootstrap processor's vCPU runs
//! after T3's checks under SVM, in the same 32-bit protected mode, where hv hides any. The root's
//! ACPI view has no IVRS, so the root finds functions only by enumerating buses, at ECAM pages from
//! the MCFG's base; the checks take the hidden functions' DeviceIDs from the root's port policy.
//! - No function on bus 0 has an IOMMU's class (08h, 06h), through the configuration ports or ECAM.
//! - Each hidden function reads all ones through the ports, in every doubleword, with CONFIG_ADDRESS
//!   reading back as written, in each byte and word of CONFIG_DATA at its first register, and in
//!   AMD's extended form of CONFIG_ADDRESS, whose bits 27:24 extend the register number; and through
//!   ECAM, in every doubleword of its page. It still does after the root writes 0 through the ports
//!   to every doubleword, the capability block's base and Enable among them, then a byte and a word
//!   to the command register, and a word to the status register. QEMU's capability registers are
//!   read-only, so the word that the root writes to the command register, which takes writes, is
//!   hv's pick: the first function's value with Interrupt Disable flipped. At the root failure that
//!   ends the run, before hv stops, hv reads that register back itself (`observe`) and logs it, and
//!   amdvi-boot checks that it still reads what it read before the root ran: a build that
//!   forwarded the root's writes would log hv's pick.
//! - Last, the vCPU says on COM2, the root's console, which checks passed, and writes the first
//!   function's command register through its ECAM page, which hv maps read-only: the write faults,
//!   a root failure, with which hv ends the run. A failed check, or a write that doesn't fault,
//!   ends it with 0x21.

use core::arch::global_asm;
use core::ptr;
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;

use super::{CHECKS_CODE, CHECKS_STACK, COM2, EXIT_PORT, FAIL};
use crate::log::{error, info};
use crate::root::platform;
use crate::stop;

/// Where the checks keep their data in the program's page, between T3's data and T3's code: the
/// address of their code (a doubleword, 0 where hv hides no function), segment 0's ECAM base for
/// bus 0 (a doubleword), the number of functions that hv hides (a word), the value that the root
/// writes to their command registers through the ports (a word), and their DeviceIDs (words), at
/// most `MAX_HIDDEN` of them.
pub(super) const ENTRY: u64 = 0x898;
const ECAM: u64 = 0x89c;
const HIDDEN: u64 = 0x8a0;
const COMMAND: u64 = 0x8a2;
const HIDDEN_IDS: u64 = 0x8a4;
const MAX_HIDDEN: usize = ((CHECKS_CODE - HIDDEN_IDS) / 2) as usize;

/// The functions of a bus, 32 devices of 8 each, which the root's enumeration reads.
const FUNCTIONS: u64 = 256;

/// CONFIG_ADDRESS's enable bit; one function's step in it, the DeviceID's in bits 23:8; and its
/// bits 27:24, which extend the register number on AMD's processors (NB_CFG's EnableCf8ExtCfg).
const ENABLE: u32 = 1 << 31;
const FUNCTION_STEP: u32 = 1 << 8;
const EXTENDED: u32 = 1 << 24;

/// The doubleword of the command register, at 04h, and the command register's Interrupt Disable,
/// which the root's write flips: a bit that QEMU's PCI functions take, and that does nothing on
/// QEMU's AMD IOMMU, whose interrupts are MSIs.
const COMMAND_REGISTER: u32 = 4;
const INTERRUPT_DISABLE: u16 = 1 << 10;

global_asm!(
    ".pushsection .rodata.hv_root_smoke_hiding, \"a\"",
    ".code32",
    ".balign 16",
    ".global hv_root_smoke_hiding_start",
    "hv_root_smoke_hiding_start:",
    // EDI holds the program's page's address. COM2's line control: 8 data bits, no parity, one
    // stop bit, and the divisor latch off, so that the lines reach the transmitter.
    "mov dx, {com2} + 3",
    "mov al, 3",
    "out dx, al",
    // The root's enumeration of bus 0: each function's class code, through the ports and then
    // through ECAM.
    "xor ebx, ebx",
    "2:",
    "mov eax, ebx",
    "shl eax, 8",
    "or eax, {class_address}",
    "mov dx, {config_address}",
    "out dx, eax",
    "mov dx, {config_data}",
    "in eax, dx",
    "shr eax, 16",
    "cmp ax, {iommu_class}",
    "je 9f",
    "mov eax, ebx",
    "shl eax, 12",
    "add eax, dword ptr [edi + {ecam}]",
    "mov eax, dword ptr [eax + 8]",
    "shr eax, 16",
    "cmp ax, {iommu_class}",
    "je 9f",
    "inc ebx",
    "cmp ebx, {functions}",
    "jb 2b",
    // Each line for COM2 follows the call that writes it.
    "call 7f",
    ".asciz \"root-smoke: no function on bus 0 has an IOMMU's class, through the ports or ECAM\\n\"",
    // Each hidden function reads all ones, before and after the root writes 0 to each of its
    // doublewords through the ports, then a byte and a word to its command register, the word
    // hv's pick, which differs from what the first function's register holds, and a word to its
    // status register.
    "call 5f",
    "xor esi, esi",
    "3:",
    "movzx eax, word ptr [edi + {hidden}]",
    "cmp esi, eax",
    "jae 4f",
    "movzx ecx, word ptr [edi + esi * 2 + {ids}]",
    "shl ecx, 8",
    "or ecx, {enable}",
    "6:",
    "mov dx, {config_address}",
    "mov eax, ecx",
    "out dx, eax",
    "mov dx, {config_data}",
    "xor eax, eax",
    "out dx, eax",
    "add ecx, 4",
    "test cl, cl",
    "jnz 6b",
    "sub ecx, {function_step} - 4",
    "mov dx, {config_address}",
    "mov eax, ecx",
    "out dx, eax",
    "mov dx, {config_data}",
    "xor eax, eax",
    "out dx, al",
    "mov ax, word ptr [edi + {command}]",
    "out dx, ax",
    "add dx, 2",
    "xor eax, eax",
    "out dx, ax",
    "inc esi",
    "jmp 3b",
    "4:",
    "call 5f",
    "call 7f",
    ".ascii \"root-smoke: each hidden function reads all ones through the ports and ECAM, \"",
    ".asciz \"before and after the root writes it through the ports\\n\"",
    "call 7f",
    ".asciz \"root-smoke: the root writes a hidden function's ECAM page\\n\"",
    // The first hidden function's command register, through its ECAM page: the write faults, and
    // hv ends the run.
    "movzx eax, word ptr [edi + {ids}]",
    "shl eax, 12",
    "add eax, dword ptr [edi + {ecam}]",
    "mov dword ptr [eax + 4], 0",
    "9:",
    "mov al, {fail}",
    "out {exit}, al",
    "8:",
    "hlt",
    "jmp 8b",
    // Each hidden function reads all ones, through the ports and through its ECAM page.
    "5:",
    "xor esi, esi",
    "22:",
    "movzx eax, word ptr [edi + {hidden}]",
    "cmp esi, eax",
    "jae 29f",
    "movzx ebx, word ptr [edi + esi * 2 + {ids}]",
    "mov ecx, ebx",
    "shl ecx, 8",
    "or ecx, {enable}",
    // Every doubleword of its configuration space, with CONFIG_ADDRESS, which hv holds, read back.
    "23:",
    "mov dx, {config_address}",
    "mov eax, ecx",
    "out dx, eax",
    "in eax, dx",
    "cmp eax, ecx",
    "jne 9b",
    "mov dx, {config_data}",
    "in eax, dx",
    "cmp eax, -1",
    "jne 9b",
    "add ecx, 4",
    "test cl, cl",
    "jnz 23b",
    // Each byte and each word of CONFIG_DATA, at its first doubleword, and that doubleword in
    // AMD's extended form.
    "sub ecx, {function_step}",
    "mov dx, {config_address}",
    "mov eax, ecx",
    "out dx, eax",
    "mov dx, {config_data}",
    "24:",
    "in al, dx",
    "cmp al, 0xff",
    "jne 9b",
    "inc dx",
    "cmp dx, {config_data} + 4",
    "jb 24b",
    "mov dx, {config_data}",
    "in ax, dx",
    "cmp ax, 0xffff",
    "jne 9b",
    "add dx, 2",
    "in ax, dx",
    "cmp ax, 0xffff",
    "jne 9b",
    "lea eax, [ecx + {extended}]",
    "mov dx, {config_address}",
    "out dx, eax",
    "mov dx, {config_data}",
    "in eax, dx",
    "cmp eax, -1",
    "jne 9b",
    // Every doubleword of its ECAM page.
    "mov eax, ebx",
    "shl eax, 12",
    "add eax, dword ptr [edi + {ecam}]",
    "xor ecx, ecx",
    "25:",
    "cmp dword ptr [eax + ecx], -1",
    "jne 9b",
    "add ecx, 4",
    "cmp ecx, {page_bytes}",
    "jb 25b",
    "inc esi",
    "jmp 22b",
    "29:",
    "ret",
    // Writes the line that follows the call, up to its NUL, to COM2, once its transmitter takes each
    // byte, and returns past the line.
    "7:",
    "pop esi",
    "26:",
    "mov dx, {com2} + 5",
    "27:",
    "in al, dx",
    "test al, 0x20",
    "jz 27b",
    "lodsb",
    "test al, al",
    "jz 28f",
    "mov dx, {com2}",
    "out dx, al",
    "jmp 26b",
    "28:",
    "jmp esi",
    ".global hv_root_smoke_hiding_end",
    "hv_root_smoke_hiding_end:",
    ".code64",
    ".popsection",
    com2 = const COM2,
    config_address = const 0xcf8,
    config_data = const 0xcfc,
    enable = const ENABLE,
    // The class code's doubleword, at offset 08h, with the enable bit.
    class_address = const ENABLE | 8,
    // An IOMMU's base class and sub-class, the class code's bits 31:16.
    iommu_class = const 0x0806,
    function_step = const FUNCTION_STEP,
    extended = const EXTENDED,
    functions = const FUNCTIONS,
    ecam = const ECAM,
    hidden = const HIDDEN,
    command = const COMMAND,
    ids = const HIDDEN_IDS,
    page_bytes = const PAGE_SIZE,
    exit = const EXIT_PORT,
    fail = const FAIL,
);

unsafe extern "C" {
    /// The checks' code and lines, from the assembly above.
    static hv_root_smoke_hiding_start: u8;
    static hv_root_smoke_hiding_end: u8;
}

/// Segment 0's ECAM frame for bus 0, which hv's hiding gives at boot (`keep`), or 0 if none.
static ECAM_FRAME: AtomicU64 = AtomicU64::new(0);

/// The DeviceID plus 1 of the function whose command register hv reads back once the root has
/// written it (`observe`), the first that the root checks, or 0 if none.
static OBSERVED: AtomicU32 = AtomicU32::new(0);

/// Keeps segment 0's ECAM frame for bus 0, `ecam`, from what hv hides from the root.
pub(super) fn keep(ecam: Option<u64>) {
    ECAM_FRAME.store(ecam.unwrap_or(0), Ordering::Relaxed);
}

/// Logs the command register of the first function that the root checks, if any, which hv reads
/// itself, once the root has written it through the ports: hv dropped the root's writes if it
/// reads the value that `place` logged, not the root's.
pub(in crate::root) fn observe() {
    if let Some(device_id) = OBSERVED.load(Ordering::Relaxed).checked_sub(1) {
        info!(
            "root-smoke: after the root's writes, PCI function {device_id:#06x}'s command register \
             reads {:#06x}",
            command(device_id as u16)
        );
    }
}

/// The command register of the function at DeviceID `device_id`, through hv's own configuration
/// access.
fn command(device_id: u16) -> u16 {
    let address = ENABLE | (u32::from(device_id) * FUNCTION_STEP) | COMMAND_REGISTER;
    platform::read_config(address) as u16
}

/// Writes the checks into the program's page, at `page`, whose address is `base`, for the PCI
/// functions that the root's port policy hides, `hidden`: their code past T3's checks' code, which
/// ends at offset `end`, and their data, with the ECAM frame that `keep` kept, and the value that
/// the root writes to their command registers, which differs from the first function's in
/// Interrupt Disable. Where hv hides no function, the program ends the run with T3's checks. Logs
/// each function that the root checks, and the first one's command register and the root's value,
/// and stops hv where the checks can't fit or can't reach an ECAM page that they read, bus 0's and
/// the hidden functions', which must lie below 4 GiB.
///
/// # Safety
///
/// The page is root RAM, which the root doesn't run in yet and hv's direct map maps.
pub(super) unsafe fn place(page: *mut u8, base: u64, end: u64, hidden: &[u16]) {
    if hidden.is_empty() {
        // SAFETY: as the caller guarantees.
        unsafe { super::write(page, ENTRY, 0, 4) };
        return;
    }
    let ecam = ECAM_FRAME.load(Ordering::Relaxed) * PAGE_SIZE;
    let pages = hidden
        .iter()
        .map(|&d| u64::from(d) + 1)
        .fold(FUNCTIONS, u64::max);
    if ecam == 0 || ecam + pages * PAGE_SIZE > 1 << 32 {
        stop::fatal(|| error!("root-smoke: the ECAM pages to check lie past the program's reach"));
    }
    if hidden.len() > MAX_HIDDEN {
        stop::fatal(|| error!("root-smoke: more hidden functions than the program checks"));
    }
    let start = &raw const hv_root_smoke_hiding_start;
    let len = &raw const hv_root_smoke_hiding_end as usize - start as usize;
    let at = end.next_multiple_of(16);
    if at + len as u64 > PAGE_SIZE - CHECKS_STACK {
        stop::fatal(|| error!("root-smoke: the hiding checks overlap their stack"));
    }
    let first = hidden[0];
    let before = command(first);
    let written = before ^ INTERRUPT_DISABLE;
    OBSERVED.store(u32::from(first) + 1, Ordering::Relaxed);
    // SAFETY: as the caller guarantees; the checks end below their stack, and their data lies
    // between T3's data and T3's code.
    unsafe {
        ptr::copy_nonoverlapping(start, page.add(at as usize), len);
        super::write(page, ENTRY, base + at, 4);
        super::write(page, ECAM, ecam, 4);
        super::write(page, HIDDEN, hidden.len() as u64, 2);
        super::write(page, COMMAND, written.into(), 2);
        for (i, &device_id) in hidden.iter().enumerate() {
            super::write(page, HIDDEN_IDS + 2 * i as u64, device_id.into(), 2);
        }
    }
    for &device_id in hidden {
        info!(
            "root-smoke: the root checks that it can't reach PCI function {device_id:#06x}, whose \
             ECAM page is at {:#x}",
            ecam + u64::from(device_id) * PAGE_SIZE
        );
    }
    info!(
        "root-smoke: PCI function {first:#06x}'s command register reads {before:#06x}, and the \
         root writes {written:#06x} to it through the ports"
    );
}
