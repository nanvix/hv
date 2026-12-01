//! Per-item, per-CPU outcomes and the final summary.

use core::fmt;
use core::sync::atomic::{AtomicU8, Ordering};

use crate::log;

pub const MAX_CPUS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Pass = 1,
    Fail = 2,
    Skip = 3,
}

impl Outcome {
    fn name(v: u8) -> &'static str {
        match v {
            1 => "PASS",
            2 => "FAIL",
            3 => "SKIP",
            _ => "-",
        }
    }
}

macro_rules! items {
    ($($id:ident => $name:literal),* $(,)?) => {
        #[derive(Clone, Copy)]
        pub enum Item { $($id),* }
        const NAMES: &[&str] = &[$($name),*];
    };
}

items! {
    Vmxon => "vmxon",
    Entry64 => "entry-64bit-ept-vpid",
    RealMode => "unrestricted-real-mode",
    EptViolation => "ept-violation",
    InveptRemap => "invept-functional",
    InveptTypes => "invept-types",
    InvvpidTypes => "invvpid-types",
    InvvpidRemap => "invvpid-functional",
    MsrBitmap => "msr-bitmap",
    IoBitmap => "io-bitmap",
    PreemptTimer => "preemption-timer",
    PreemptHlt => "preemption-timer-in-hlt",
    ExtIntAck => "ext-intr-exit-ack",
    ExtIntPending => "ext-intr-exit-noack",
    LapicXapicL2 => "l2-xapic-mmio",
    LapicX2apicL2 => "l2-x2apic-msr",
    SelfIpiL2 => "l2-self-ipi-exit",
    SelfNmi => "nmi-exit-self",
    CrossNmi => "nmi-exit-cross-cpu",
    IntrWindow => "intr-window-exit",
    Injection => "event-injection",
    TripleFault => "l2-triple-fault",
    InitExit => "init-exit",
    WaitSipi => "wait-for-sipi-entry",
    SipiExit => "sipi-exit",
    SipiStart => "sipi-real-mode-start",
    Migration => "vmcs-migration",
    Concurrent => "multi-vcpu-l2",
    XsaveEbx => "cpuid-0xd-ebx-dynamic",
    Dmar => "dmar-table",
    VtdRegs => "vtd-registers",
    DmaPass => "dma-untranslated",
    DmaBlocked => "dma-blocked-fault",
    DmaRemap => "dma-remapped",
}

static TABLE: [[AtomicU8; MAX_CPUS]; NAMES.len()] =
    [const { [const { AtomicU8::new(0) }; MAX_CPUS] }; NAMES.len()];

pub fn record(cpu: usize, item: Item, outcome: Outcome, detail: fmt::Arguments) {
    TABLE[item as usize][cpu].store(outcome as u8, Ordering::Relaxed);
    log!(
        "RESULT cpu{} {} {} {}",
        cpu,
        NAMES[item as usize],
        Outcome::name(outcome as u8),
        detail
    );
}

pub fn pass(cpu: usize, item: Item, detail: fmt::Arguments) {
    record(cpu, item, Outcome::Pass, detail);
}

pub fn fail(cpu: usize, item: Item, detail: fmt::Arguments) {
    record(cpu, item, Outcome::Fail, detail);
}

pub fn skip(cpu: usize, item: Item, detail: fmt::Arguments) {
    record(cpu, item, Outcome::Skip, detail);
}

pub fn check(cpu: usize, item: Item, ok: bool, detail: fmt::Arguments) {
    record(
        cpu,
        item,
        if ok { Outcome::Pass } else { Outcome::Fail },
        detail,
    );
}

pub fn summary(ncpus: usize) {
    log!("=== SUMMARY (per CPU) ===");
    for (i, name) in NAMES.iter().enumerate() {
        let mut line = heapless_line();
        for slot in TABLE[i].iter().take(ncpus.min(MAX_CPUS)) {
            line.push(Outcome::name(slot.load(Ordering::Relaxed)));
        }
        log!("SUMMARY {:<26} {}", name, line);
    }
}

/// Fixed-capacity list of per-CPU outcome names, printed space-separated.
struct Line {
    items: [&'static str; MAX_CPUS],
    len: usize,
}

fn heapless_line() -> Line {
    Line {
        items: [""; MAX_CPUS],
        len: 0,
    }
}

impl Line {
    fn push(&mut self, s: &'static str) {
        if self.len < MAX_CPUS {
            self.items[self.len] = s;
            self.len += 1;
        }
    }
}

impl fmt::Display for Line {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, s) in self.items[..self.len].iter().enumerate() {
            write!(f, "{}cpu{}={}", if i == 0 { "" } else { " " }, i, s)?;
        }
        Ok(())
    }
}
