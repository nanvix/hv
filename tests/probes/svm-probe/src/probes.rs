// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks, in order. Each prints `PASS:` or `FAIL:` with what it compared, and `INFO:` lines
//! record what has no expected value, such as the features that a CPU may lack.

use core::fmt::{self, Write as _};

use crate::guest::{self, at};
use crate::idt::{self, GUEST_IDT, IPI};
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
            && self.info1 & 0x7d == 0x10 | input as u64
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

/// A value, shown in hexadecimal.
struct Hex(u64);

impl fmt::Display for Hex {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:#x}", self.0)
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
    let start = x86::rdtsc();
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
    idt::init();
    x86::lapic_init();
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
    probe.invalid();
    probe.legacy();
    probe.tlb();
    probe.vmload_vmsave();
    probe.gif();
    probe.interrupts();
    probe.injection();
    probe.tsc(features);
    probe.speed();
    say!("INFO: the checks took {} TSC ticks", x86::rdtsc() - start);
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

/// The value that L2 left in `guest::OUT`.
fn out() -> Hex {
    // SAFETY: L2 has exited, so only L1 runs.
    Hex(unsafe { (&raw const guest::OUT).read_volatile() })
}

/// Clears `guest::OUT`, so that a snippet that doesn't reach its store leaves 0, not an earlier
/// result.
fn clear_out() {
    // SAFETY: L2 doesn't run.
    unsafe { (&raw mut guest::OUT).write_volatile(0) };
}

impl Probe {
    fn check(&mut self, passed: bool, name: &str, detail: impl fmt::Display) {
        say!("{}: {name}: {detail}", if passed { "PASS" } else { "FAIL" });
        self.passed &= passed;
    }

    /// Sets the VMCB up to run the snippet at `rip` in 64-bit mode at CPL 0, on L1's page tables,
    /// GDT, and control registers, and L2's IDT, with ASID 1, nested paging, and the intercepts that
    /// every check needs: CPUID, HLT, I/O, shutdown, VMRUN, VMMCALL, #UD, #DF, #GP, and #PF.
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
        v.set(IDTR + 4, 0xfffu32);
        v.set(IDTR + 8, (&raw mut GUEST_IDT) as u64);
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

    /// VMRUN's consistency checks (APM Vol. 2 §15.5.1) on 4 illegal states.
    fn invalid(&mut self) {
        type Case = (&'static str, fn(Vmcb));
        let cases: [Case; 4] = [
            ("VMRUN refuses ASID 0", |v| v.set(ASID, 0u32)),
            ("VMRUN refuses no VMRUN intercept", |v| {
                v.set(MISC2, VMMCALL)
            }),
            ("VMRUN refuses EFER.SVME clear", |v| {
                v.set(svm::EFER, v.get::<u64>(svm::EFER) & !x86::SVME)
            }),
            ("VMRUN refuses CR0.NW without CR0.CD", |v| {
                v.set(CR0, (v.get::<u64>(CR0) & !(1 << 30)) | 1 << 29)
            }),
        ];
        for (what, change) in cases {
            self.setup(at(guest::guest_cpuid));
            change(self.vmcb);
            let e = self.run();
            self.check(e.code == EXIT_INVALID, what, e);
        }
    }

    /// Sets the VMCB up as `setup` does, from `guest_cpuid`'s CPUID, but for L2 in 32-bit protected
    /// mode with CR3 `cr3`: with 32-bit paging on [`svm::pd32`]'s 4 MiB pages and EFER.LME clear if
    /// `paging`, and otherwise with paging off and EFER.LME set. EFER.LMA is clear either way.
    /// TLB_CONTROL 1 flushes every translation at VMRUN, so that L2 reaches its CPUID only through a
    /// walk from this CR3, not through one that an earlier run cached under the same ASID.
    fn legacy_setup(&self, paging: bool, cr3: u64) {
        let v = self.vmcb;
        self.setup(at(guest::guest_cpuid_at));
        let efer = v.get::<u64>(svm::EFER) & !x86::LMA;
        if paging {
            v.set(svm::EFER, efer & !x86::LME);
            v.set(CR4, (v.get::<u64>(CR4) & !x86::PAE) | x86::PSE);
        } else {
            v.set(svm::EFER, efer);
            v.set(CR0, v.get::<u64>(CR0) & !x86::PG);
        }
        v.set(CR3, cr3);
        v.set(TLB_CONTROL, 1u8);
        segment(v, CS, 0x08, 0xc9b);
    }

    /// VMRUN outside long mode, where CR3 holds 32 bits (APM Vol. 2 §5.2.1), and where the APM
    /// doesn't say which of its bits 63:32 count among the "MBZ bit[s] of CR3" that VMRUN refuses
    /// (§15.5.1). L2 starts at a CPUID, which exits, with paging off and EFER.LME set, as right after
    /// the step out of long mode that clears CR0.PG, and then with 32-bit paging. Each runs with a CR3
    /// below 4 GiB, which VMRUN must accept, and then with bit 32, the first bit at or above the
    /// physical-address width, and bit 63 set in turn. The INFO lines report each with its exit:
    /// refused (VMEXIT_INVALID), ran L2 to its CPUID, or exited before its CPUID, such as on a nested
    /// page fault.
    fn legacy(&mut self) {
        let width = x86::cpuid(0x8000_0008, 0)[0] & 0xff;
        let pd = svm::pd32();
        let cpuid = at(guest::guest_cpuid_at);
        for (mode, paging) in [("paging off, EFER.LME set", false), ("32-bit paging", true)] {
            self.legacy_setup(paging, pd);
            let e = self.run();
            let ran = e.code == EXIT_CPUID && e.rip == cpuid;
            let detail = format_args!("{mode}, {e}");
            self.check(ran, "VMRUN runs L2 outside long mode", detail);
            for bit in [32, width, 63] {
                let cr3 = pd | 1 << bit;
                self.legacy_setup(paging, cr3);
                let e = self.run();
                let verdict = match (e.code, e.rip) {
                    (EXIT_INVALID, _) => "refused",
                    (EXIT_CPUID, rip) if rip == cpuid => "ran L2 to its CPUID",
                    _ => "exited before its CPUID",
                };
                say!(
                    "INFO: VMRUN outside long mode, {mode}, CR3 bit {bit} set ({cr3:#x}): {verdict}, {e}"
                );
            }
        }
    }

    /// Reads SMALL's first page in L2, with it mapped to `host`, after VMRUN with `asid` and
    /// `control` in TLB_CONTROL. A run that doesn't end in L2's HLT fails, and reads 0.
    fn small(&mut self, host: u64, asid: u32, control: u8) -> Hex {
        svm::remap_small(host);
        self.setup(at(guest::guest_small));
        self.vmcb.set(ASID, asid);
        self.vmcb.set(TLB_CONTROL, control);
        clear_out();
        let e = self.run();
        if e.code != EXIT_HLT {
            self.check(false, "SMALL's read", e);
        }
        out()
    }

    /// Whether a nested-table change reaches L2 without a TLB flush, with TLB_CONTROL's flush, and
    /// with another ASID, and whether INVLPGA runs.
    fn tlb(&mut self) {
        // SAFETY: SMALL's first two pages are RAM that only these checks use.
        unsafe {
            (SMALL as *mut u64).write_volatile(0xaaaa);
            ((SMALL + 4096) as *mut u64).write_volatile(0xbbbb);
        }
        let read = self.small(SMALL, 1, 0);
        self.check(read.0 == 0xaaaa, "nested map", read);
        let read = self.small(SMALL + 4096, 1, 0);
        let tlb = if read.0 == 0xaaaa { "kept" } else { "flushed" };
        say!("INFO: TLB: a nested remap, then VMRUN with ASID 1 and no flush: {tlb} ({read})");
        let read = self.small(SMALL + 4096, 1, 1);
        self.check(read.0 == 0xbbbb, "TLB_CONTROL 1 flushes", read);
        let read = self.small(SMALL, 2, 0);
        self.check(read.0 == 0xaaaa, "a new ASID sees the remap", read);
        svm::invlpga(SMALL, 1);
        self.check(true, "INVLPGA", "no fault");
    }

    /// VMLOAD and VMSAVE, through IA32_KERNEL_GS_BASE and IA32_LSTAR, and what VMLOAD makes of a
    /// non-canonical address.
    fn vmload_vmsave(&mut self) {
        let [a, b] = [0, 1].map(|i| Vmcb(svm::page(&raw mut SCRATCH).wrapping_add(4096 * i)));
        let saved = [x86::rdmsr(x86::KERNEL_GS_BASE), x86::rdmsr(x86::LSTAR)];
        svm::vmsave(a);
        a.set(svm::KERNEL_GS_BASE, 0x1111_2222_3333u64);
        a.set(svm::LSTAR, 0xffff_8000_1234_5678u64);
        svm::vmload(a);
        let (gs, lstar) = (x86::rdmsr(x86::KERNEL_GS_BASE), x86::rdmsr(x86::LSTAR));
        let loaded = gs == 0x1111_2222_3333 && lstar == 0xffff_8000_1234_5678;
        let detail = format_args!("KernelGsBase {gs:#x}, LSTAR {lstar:#x}");
        self.check(loaded, "VMLOAD", detail);
        x86::wrmsr(x86::KERNEL_GS_BASE, 0x4444_5555_6666);
        svm::vmsave(b);
        let stored = Hex(b.get(svm::KERNEL_GS_BASE));
        self.check(stored.0 == 0x4444_5555_6666, "VMSAVE", stored);
        a.set(svm::KERNEL_GS_BASE, 0x1111_2222_3333_4444u64);
        svm::vmload(a);
        let gs = x86::rdmsr(x86::KERNEL_GS_BASE);
        say!("INFO: VMLOAD of the non-canonical KernelGsBase 0x1111222233334444 loads {gs:#x}");
        x86::wrmsr(x86::KERNEL_GS_BASE, saved[0]);
        x86::wrmsr(x86::LSTAR, saved[1]);
    }

    /// CLGI holds a pending interrupt back from L1, with RFLAGS.IF set, until STGI.
    fn gif(&mut self) {
        let before = idt::irqs();
        svm::clgi();
        x86::sti();
        x86::self_ipi(IPI);
        x86::spin(100_000);
        let held = idt::irqs() - before;
        svm::stgi();
        x86::spin(100_000);
        let taken = idt::irqs() - before;
        x86::cli();
        self.check(
            held == 0,
            "CLGI holds an interrupt",
            format_args!("{held} taken"),
        );
        self.check(
            taken == 1,
            "STGI releases it",
            format_args!("{taken} taken"),
        );
    }

    /// The INTR and VINTR intercepts, and a virtual interrupt that reaches L2's IDT.
    fn interrupts(&mut self) {
        let v = self.vmcb;
        self.setup(at(guest::guest_sti));
        v.set(MISC1, v.get::<u32>(MISC1) | INTR);
        v.set(INT_CTL, V_INTR_MASKING);
        let before = idt::irqs();
        svm::clgi();
        x86::sti();
        x86::self_ipi(IPI);
        svm::vmrun(v);
        let e = Exit::of(v);
        svm::stgi();
        x86::spin(100_000);
        x86::cli();
        self.check(e.code == EXIT_INTR, "INTR intercept", e);
        let taken = idt::irqs() - before;
        self.check(
            taken == 1,
            "L1 takes it after STGI",
            format_args!("{taken} taken"),
        );

        let request = V_IRQ | 0xf << 16 | V_INTR_MASKING | 0x30 << 32;
        self.setup(at(guest::guest_sti));
        v.set(MISC1, v.get::<u32>(MISC1) | VINTR);
        v.set(INT_CTL, request);
        let e = self.run();
        self.check(e.code == EXIT_VINTR, "VINTR intercept", e);

        idt::gate(&raw mut GUEST_IDT, 0x30, at(guest::guest_vector_30));
        clear_out();
        self.setup(at(guest::guest_sti));
        v.set(INT_CTL, request);
        let e = self.run();
        let (vector, ctl) = (out(), Hex(v.get(INT_CTL)));
        let delivered = e.code == EXIT_HLT && vector.0 == 0x30 && ctl.0 & V_IRQ == 0;
        let detail = format_args!("vector {vector}, INT_CTL {ctl}, {e}");
        self.check(delivered, "V_IRQ delivery", detail);
    }

    /// EVENTINJ, and the EXITINTINFO of an injection that faults: an external interrupt through an
    /// IDT in the nested map's hole.
    fn injection(&mut self) {
        let v = self.vmcb;
        self.setup(at(guest::guest_cpuid));
        v.set(IDTR + 8, HOLE);
        v.set(EVENT_INJ, 1u64 << 31 | 0x31);
        let e = self.run();
        let npf = e.code == EXIT_NPF && e.info2 == HOLE + 0x31 * 16;
        self.check(npf && e.int_info == 1 << 31 | 0x31, "EXITINTINFO", e);
    }

    /// TSC_OFFSET, and whether TSC scaling is offered.
    fn tsc(&mut self, features: u32) {
        let offset = 1u64 << 40;
        self.setup(at(guest::guest_tsc));
        self.vmcb.set(TSC_OFFSET, offset);
        clear_out();
        let before = x86::rdtsc();
        let e = self.run();
        let after = x86::rdtsc();
        let read = out().0;
        let ok = e.code == EXIT_HLT && before + offset <= read && read <= after + offset;
        let detail = format_args!("L1 {before:#x} to {after:#x}, L2 {read:#x}");
        self.check(ok, "TSC_OFFSET", detail);
        let scaling = if features & 1 << 4 != 0 {
            "offered"
        } else {
            "not offered"
        };
        say!("INFO: TSC scaling (TscRateMsr): {scaling}");
    }

    /// How long an exit's round trip takes, in TSC ticks: L2 runs CPUID, and L1 resumes it there.
    fn speed(&mut self) {
        const TRIPS: u64 = 100_000;
        self.setup(at(guest::guest_cpuid));
        let cpuid = at(guest::guest_cpuid_at);
        let start = x86::rdtsc();
        for _ in 0..TRIPS {
            self.vmcb.set(RIP, cpuid);
            svm::run(self.vmcb);
        }
        let ticks = x86::rdtsc() - start;
        let each = ticks / TRIPS;
        say!("INFO: {TRIPS} CPUID exits took {ticks} TSC ticks, {each} each");
    }
}
