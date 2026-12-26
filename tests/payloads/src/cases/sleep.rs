// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Sleep states. Under hv, the root may power the machine off but not suspend it, because hv
//! couldn't resume: hv drops a write to a PM1 control register that sets SLP_EN with a sleep type
//! other than \_S5_'s, soft off, and lets every other access through (docs/PLAN.md section 4.3,
//! `root-vmx`). Natively, such a request would suspend the machine, so only runs under hv make one.
//! The case runs last: if a request suspends the machine, the run's timeout reports it. A child's
//! run ends with the request for \_S5_, which its VMM takes ([`power_off`]).

use crate::acpi::{self, Acpi};
use crate::boot::Info;
use crate::harness::Harness;
use crate::x86;

/// The FADT's PM1a_CNT_BLK and PM1_CNT_LEN, and, from ACPI 2.0, X_PM1a_CNT_BLK.
const PM1A_CNT_BLK: usize = 64;
const PM1_CNT_LEN: usize = 89;
const X_PM1A_CNT_BLK: usize = 172;
/// PM1 control's SLP_TYP field, bits 12:10, and SLP_EN, bit 13.
const SLP_TYP_SHIFT: u32 = 10;
const SLP_TYP: u16 = 7 << SLP_TYP_SHIFT;
const SLP_EN: u16 = 1 << 13;

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let acpi = unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) };
    let Some(pm1) = acpi.ok().as_ref().and_then(Pm1::new) else {
        h.skip(
            "the PM1 control checks",
            "the FADT names no PM1a control port, or the DSDT no \\_S3_ type, or \\_S3_'s is \\_S5_'s",
        );
        return;
    };
    h.check(
        "a PM1a control write without SLP_EN goes through",
        pm1.takes_a_type(),
    );
    h.check_under_hv("a request for S3 is dropped", || pm1.drops(Width::Word));
    h.check_under_hv(
        "a request for S3 through PM1a control's high byte is dropped",
        || pm1.drops(Width::HighByte),
    );
}

/// The PM1a control register's port, and \_S3_'s sleep type for it.
struct Pm1 {
    port: u16,
    s3: u16,
}

/// How a request reaches PM1a control: a 16-bit write, or an 8-bit one to the byte with SLP_TYP
/// and SLP_EN.
enum Width {
    Word,
    HighByte,
}

impl Pm1 {
    /// PM1a control, if the FADT names it in I/O space, 16 bits wide, and \_S3_'s sleep type for
    /// it, if the DSDT has one that differs from \_S5_'s, which hv lets through.
    fn new(acpi: &Acpi) -> Option<Self> {
        let fadt = acpi.find(b"FACP")?;
        let port = acpi::fixed_port(fadt, PM1A_CNT_BLK, X_PM1A_CNT_BLK)?;
        let wide = *fadt.get(PM1_CNT_LEN)? >= 2;
        let dsdt = acpi.dsdt()?;
        let s3 = acpi::sleep_type(dsdt, b"_S3_")?;
        let s5 = acpi::sleep_type(dsdt, b"_S5_");
        (port != u16::MAX && wide && s5 != Some(s3)).then_some(Self {
            port,
            s3: s3.into(),
        })
    }

    /// Whether PM1a control reads back another sleep type, written without SLP_EN, before it gets
    /// its value back. Only SLP_TYP counts: the other bits belong to the platform.
    fn takes_a_type(&self) -> bool {
        // SAFETY: without SLP_EN, the writes only set the sleep type, which no request uses; the
        // second one restores it.
        unsafe {
            let before = x86::inw(self.port) & !SLP_EN;
            let written = before ^ (1 << SLP_TYP_SHIFT);
            x86::outw(self.port, written);
            let read = x86::inw(self.port);
            x86::outw(self.port, before);
            read & SLP_TYP == written & SLP_TYP
        }
    }

    /// Whether a request for S3 through `width` is dropped: the payload runs on, and PM1a control
    /// keeps the sleep type that it had before, another one than S3's, so that a policy that only
    /// drops SLP_EN shows too. Only SLP_TYP counts: the other bits belong to the platform. PM1a
    /// control then gets its value back.
    fn drops(&self, width: Width) -> bool {
        // SAFETY: without SLP_EN, the first write only sets a sleep type, which no request uses.
        // Only runs under hv make the request, which hv drops; if it didn't, the machine would
        // suspend, and the payload wouldn't run on to break anything. The last write restores
        // PM1a control.
        unsafe {
            let before = x86::inw(self.port) & !SLP_EN;
            let seeded = (before & !SLP_TYP) | ((self.s3 ^ 1) << SLP_TYP_SHIFT);
            x86::outw(self.port, seeded);
            let request = (seeded & !SLP_TYP) | (self.s3 << SLP_TYP_SHIFT) | SLP_EN;
            match width {
                Width::Word => x86::outw(self.port, request),
                Width::HighByte => x86::outb(self.port + 1, request.to_le_bytes()[1]),
            }
            let after = x86::inw(self.port);
            x86::outw(self.port, before);
            after & SLP_TYP == seeded & SLP_TYP
        }
    }
}

/// Powers the machine off, by a request for \_S5_ through PM1a control. Returns if the FADT names no
/// such port, the DSDT no such state, or the platform doesn't take the request.
pub fn power_off(boot: &Info) {
    // SAFETY: the RSDP leads to tables in RAM.
    let acpi = unsafe { Acpi::new(acpi::rsdp(boot.rsdp)) };
    let request = acpi.ok().and_then(|acpi| {
        let port = acpi::fixed_port(acpi.find(b"FACP")?, PM1A_CNT_BLK, X_PM1A_CNT_BLK)?;
        Some((port, acpi::sleep_type(acpi.dsdt()?, b"_S5_")?))
    });
    if let Some((port, s5)) = request {
        // SAFETY: the request ends the machine, with its memory.
        unsafe { x86::outw(port, u16::from(s5) << SLP_TYP_SHIFT | SLP_EN) };
    }
}
