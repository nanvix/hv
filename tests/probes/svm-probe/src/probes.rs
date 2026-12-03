// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks, in order. Each prints `PASS:` or `FAIL:` with what it compared, and `INFO:` lines
//! record what has no expected value, such as the features that a CPU may lack.

use core::fmt::{self, Write as _};

use crate::guest::{self, at};
use crate::serial::Com1;
use crate::svm::{self, *};
use crate::{say, x86};

/// CPUID 8000_000Ah EDX's feature bits.
const FEATURES: [(u32, &str); 16] = [
    (0, "NP"),
    (1, "LbrVirt"),
    (2, "SVML"),
    (3, "NRIPS"),
    (4, "TscRateMsr"),
    (5, "VmcbClean"),
    (6, "FlushByAsid"),
    (7, "DecodeAssists"),
    (10, "PauseFilter"),
    (12, "PauseFilterThreshold"),
    (13, "AVIC"),
    (15, "VMSAVEvirt"),
    (16, "VGIF"),
    (17, "GMET"),
    (25, "VNMI"),
    (28, "SvmeAddrChk"),
];

/// What a #VMEXIT left in the VMCB.
#[derive(Clone, Copy)]
struct Exit {
    code: u64,
    info1: u64,
    info2: u64,
    int_info: u64,
    rip: u64,
    nrip: u64,
}

impl Exit {
    fn of(v: Vmcb) -> Self {
        Self {
            code: v.get(EXIT_CODE),
            info1: v.get(EXIT_INFO1),
            info2: v.get(EXIT_INFO2),
            int_info: v.get(EXIT_INT_INFO),
            rip: v.get(RIP),
            nrip: v.get(NRIP),
        }
    }

    /// An I/O exit for port 80h, 8 bits wide, neither a string nor repeated, and an IN if `input`.
    fn port_80(self, input: bool) -> bool {
        self.code == EXIT_IOIO
            && self.info1 >> 16 == 0x80
            && self.info1 & 0x1d == 0x10 | input as u64
    }
}

impl fmt::Display for Exit {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "exit {:#x}, EXITINFO1 {:#x}, EXITINFO2 {:#x}, EXITINTINFO {:#x}, RIP {:#x}, nRIP {:#x}",
            self.code, self.info1, self.info2, self.int_info, self.rip, self.nrip
        )
    }
}

struct Probe {
    passed: bool,
    vmcb: Vmcb,
    iopm: u64,
    msrpm: u64,
    npt: u64,
}

/// Runs every check, and says whether they all passed.
pub fn run() -> bool {
    x86::cli();
    say!("svm-probe: nested SVM under QEMU (throwaway; docs/nested-svm-probe.md)");
    let [_, ebx, ecx, edx] = x86::cpuid(0, 0);
    let vendor = [ebx, edx, ecx].map(u32::to_le_bytes);
    let vendor = core::str::from_utf8(vendor.as_flattened()).unwrap_or("?");
    let svm = x86::cpuid(0x8000_0001, 0)[2] & 1 << 2 != 0;
    let [revision, asids, _, features] = x86::cpuid(0x8000_000a, 0);
    let _ = write!(
        Com1,
        "INFO: {vendor}, SVM {svm}, revision {revision}, {asids} ASIDs, "
    );
    let _ = write!(Com1, "CPUID 8000_000Ah EDX {features:#x}:");
    for (bit, name) in FEATURES {
        let on = if features >> bit & 1 != 0 { '+' } else { '-' };
        let _ = write!(Com1, " {name}{on}");
    }
    say!();
    if !svm {
        say!("FAIL: SVM: CPUID 8000_0001h ECX[2] is clear");
        return false;
    }
    let vm_cr = x86::rdmsr(x86::VM_CR);
    x86::wrmsr(x86::EFER, x86::rdmsr(x86::EFER) | x86::SVME);
    x86::wrmsr(x86::VM_HSAVE_PA, svm::page(&raw mut HSAVE) as u64);
    let efer = x86::rdmsr(x86::EFER);
    say!("INFO: VM_CR {vm_cr:#x} (SVMDIS is bit 4), EFER {efer:#x}");
    let (iopm, msrpm) = svm::maps();
    let vmcb = Vmcb(svm::page(&raw mut VMCB));
    let mut probe = Probe {
        passed: true,
        vmcb,
        iopm,
        msrpm,
        npt: svm::npt(),
    };
    probe.exits();
    let verdict = if probe.passed { "passed" } else { "failed" };
    say!("svm-probe: {verdict}");
    probe.passed
}

/// Sets segment register `field` to a flat segment with `selector` and VMCB-format `attributes`.
fn segment(v: Vmcb, field: usize, selector: u16, attributes: u16) {
    v.set(field, selector);
    v.set(field + 2, attributes);
    v.set(field + 4, u32::MAX);
    v.set(field + 8, 0u64);
}

impl Probe {
    fn check(&mut self, passed: bool, name: &str, detail: impl fmt::Display) {
        say!("{}: {name}: {detail}", if passed { "PASS" } else { "FAIL" });
        self.passed &= passed;
    }

    /// Sets the VMCB up to run the snippet at `rip` in 64-bit mode at CPL 0, on L1's page tables,
    /// GDT, and control registers, with ASID 1, nested paging, and the intercepts that every check
    /// needs: CPUID, HLT, I/O, shutdown, VMRUN, VMMCALL, #UD, #DF, #GP, and #PF. L2's IDT is empty.
    fn setup(&self, rip: u64) {
        let v = self.vmcb;
        v.clear();
        v.set(MISC1, CPUID | HLT | IOIO | SHUTDOWN);
        v.set(MISC2, VMRUN | VMMCALL);
        v.set(EXCEPTIONS, 1u32 << 6 | 1 << 8 | 1 << 13 | 1 << 14);
        v.set(IOPM_BASE, self.iopm);
        v.set(MSRPM_BASE, self.msrpm);
        v.set(ASID, 1u32);
        v.set(NP_ENABLE, 1u64);
        v.set(N_CR3, self.npt);
        segment(v, ES, 0x10, 0xc93);
        segment(v, CS, 0x08, 0xa9b);
        segment(v, SS, 0x10, 0xc93);
        segment(v, DS, 0x10, 0xc93);
        let (limit, base) = x86::gdtr();
        v.set(GDTR + 4, u32::from(limit));
        v.set(GDTR + 8, base);
        v.set(svm::EFER, x86::rdmsr(x86::EFER));
        let [cr0, cr3, cr4] = x86::crs();
        v.set(CR0, cr0);
        v.set(CR3, cr3);
        v.set(CR4, cr4);
        v.set(DR7, 0x400u64);
        v.set(DR6, 0xffff_0ff0u64);
        v.set(RFLAGS, 2u64);
        v.set(RIP, rip);
        v.set(RSP, guest::stack_top());
        v.set(G_PAT, 0x0007_0406_0007_0406u64);
    }

    /// Runs the VMCB's guest and returns its exit.
    fn run(&self) -> Exit {
        svm::run(self.vmcb);
        Exit::of(self.vmcb)
    }

    /// Records the next RIP that SVM saved for an exit before the instruction at `next`.
    fn nrip(e: Exit, what: &str, next: u64) {
        let saved = match e.nrip {
            0 => "none",
            n if n == next => "the next instruction",
            _ => "wrong",
        };
        say!("INFO: nRIP after {what}: {:#x} ({saved})", e.nrip);
    }

    /// The CPUID, HLT, I/O, and nested-page-fault exits, with their exit information, and the
    /// decode assists' instruction bytes and CR3-write information.
    fn exits(&mut self) {
        let v = self.vmcb;
        self.setup(at(guest::guest_cpuid));
        let e = self.run();
        let (cpuid, next) = (at(guest::guest_cpuid_at), at(guest::guest_cpuid_next));
        self.check(e.code == EXIT_CPUID && e.rip == cpuid, "CPUID exit", e);
        Self::nrip(e, "CPUID", next);
        v.set(RIP, cpuid + 2);
        let e = self.run();
        self.check(e.code == EXIT_HLT && e.rip == next, "HLT exit", e);
        Self::nrip(e, "HLT", next + 1);

        self.setup(at(guest::guest_io));
        let e = self.run();
        let (out, input) = (at(guest::guest_io_out_at), at(guest::guest_io_in_at));
        let sent = e.port_80(false) && e.rip == out && e.info2 == out + 2;
        self.check(sent, "OUT exit", e);
        Self::nrip(e, "OUT", out + 2);
        v.set(RIP, e.info2);
        let e = self.run();
        let read = e.port_80(true) && e.rip == input && e.info2 == input + 1;
        self.check(read, "IN exit", e);
        v.set(RIP, e.info2);
        let e = self.run();
        self.check(e.code == EXIT_HLT, "resuming at EXITINFO2", e);

        self.setup(at(guest::guest_hole));
        let e = self.run();
        let npf = e.code == EXIT_NPF && e.info2 == guest::HOLE_READ && e.info1 & 1 == 0;
        self.check(npf, "nested page fault", e);
        let fetched = usize::from(v.get::<u8>(FETCHED).min(15));
        let bytes: [u8; 15] = core::array::from_fn(|i| v.get(FETCHED + 1 + i));
        let bytes = &bytes[..fetched];
        say!("INFO: decode assists: the fault fetched {fetched} bytes {bytes:02x?}");

        self.setup(at(guest::guest_cr3));
        v.set(CR_WRITES, 1u16 << 3);
        let e = self.run();
        self.check(e.code == EXIT_CR3_WRITE, "CR3 write exit", e);
        let info = e.info1;
        say!("INFO: decode assists: CR3 write EXITINFO1 {info:#x} (bit 63: its GPR)");
    }
}
