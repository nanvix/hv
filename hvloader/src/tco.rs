// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's watchdog, which `[ladder]` has hvloader arm right before hand-over
//! (`hvloader_core::tco`): the TCO's registers, through the ports, and GCS, through the root
//! complex's register block, which the firmware's identity map covers.

use hv_bm_format::bootinfo::{Reading, tco as record};
use hv_intrinsics::port;
use hvloader_core::tco::{self, Location};

use crate::console::println;
use crate::error::{Error, Result};
use crate::pci;

/// The platform's watchdog of a boot under `[ladder]`: the TCO, if hvloader found one that it
/// knows, the seconds after which it resets the machine unless the OS takes it over, and the TCO
/// as hvloader left it when it armed it, if it tried.
pub struct Watchdog {
    tco: Result<Tco>,
    seconds: u16,
    armed: Option<[Reading; 3]>,
}

/// A TCO, and its TCO1_STS, TCO2_STS, and TCO1_CNT, and GCS, as hvloader found them.
struct Tco {
    location: Location,
    status: [(u16, u16); 3],
    gcs: u32,
}

impl Watchdog {
    /// Finds the TCO and reads its status before anything clears it, and logs whether its timer ran
    /// out a second time before this boot, which resets the machine unless NO_REBOOT is set, and the
    /// `seconds` that hvloader arms it for.
    pub fn find(seconds: u16) -> Self {
        let tco = Tco::find();
        match &tco {
            Ok(tco) => {
                println!(
                    "hvloader: the platform's watchdog is the ICH9 TCO at {:#x}; hvloader arms it \
                     for {seconds} seconds right before hand-over",
                    tco.location.base
                );
                let [_, (_, tco2_sts), _] = tco.status;
                if tco2_sts & tco::SECOND_TO_STS != 0 {
                    println!(
                        "hvloader: the platform's watchdog ran out a second time before this \
                         boot, which resets the machine unless NO_REBOOT was set"
                    );
                }
            }
            Err(error) => println!("hvloader: {error}"),
        }
        Self {
            tco,
            seconds,
            armed: None,
        }
    }

    /// The record's readings of the TCO as hvloader found it, if it found it (`bootinfo.bin`'s
    /// section 11): TCO1_STS, TCO2_STS, and TCO1_CNT, by their offsets from TCOBASE, and GCS.
    pub fn found(&self) -> Option<[Reading; 4]> {
        let tco = self.tco.as_ref().ok()?;
        let [tco1_sts, tco2_sts, tco1_cnt] = tco.status.map(|(offset, value)| Reading {
            space: Reading::TCO,
            index: u32::from(offset),
            value: u64::from(value),
        });
        let gcs = Reading {
            space: Reading::RCBA,
            index: record::GCS,
            value: u64::from(tco.gcs),
        };
        Some([tco1_sts, tco2_sts, tco1_cnt, gcs])
    }

    /// The record's readings of the TCO as hvloader left it when it armed it, if it tried
    /// (`bootinfo.bin`'s section 12): TCO1_CNT, TCO_TMR, and GCS.
    pub fn armed(&self) -> Option<[Reading; 3]> {
        self.armed
    }

    /// Arms the watchdog, so that it resets the machine about `seconds` from now, unless the OS
    /// reloads it. It keeps the TCO as it leaves it, for the record, whether it succeeds or not.
    pub fn arm(&mut self) -> Result<()> {
        match &self.tco {
            Ok(tco) => {
                let armed = tco.arm(self.seconds);
                self.armed = Some(tco.readings());
                armed
            }
            Err(error) => Err(Error::new(error)),
        }
    }
}

impl Tco {
    /// Finds the ICH9 LPC bridge's TCO, as the firmware set the bridge up, and reads its status
    /// and GCS.
    fn find() -> Result<Self> {
        let config = |offset| pci::read(pci::address(tco::LPC_DEVICE, 0, offset));
        let ids = config(0);
        let location = tco::locate(
            ids,
            config(tco::PMBASE),
            config(tco::ACPI_CNTL),
            config(tco::RCBA),
        )
        .map_err(|missing| {
            Error::new(format_args!("no watchdog that hvloader knows: {missing:?}"))
        })?;
        let status = [tco::TCO1_STS, tco::TCO2_STS, tco::TCO1_CNT]
            .map(|offset| (offset, read(location.base, offset)));
        let gcs = gcs(&location);
        Ok(Self {
            location,
            status,
            gcs,
        })
    }

    /// Arms the timer for `seconds`: halts it, sets its ticks, clears the status bits that an
    /// earlier timeout left, lets its second timeout reset the machine, reloads it, and starts it,
    /// as Linux's iTCO_wdt does.
    fn arm(&self, seconds: u16) -> Result<()> {
        let ticks = tco::ticks(seconds).ok_or_else(|| {
            Error::new(format_args!(
                "the watchdog runs at most {} seconds, not {seconds}",
                tco::MAX_SECONDS
            ))
        })?;
        self.write(tco::TCO1_CNT, self.read(tco::TCO1_CNT) | tco::TMR_HLT);
        let tmr = self.read(tco::TCO_TMR) & !tco::TMR_TICKS;
        self.write(tco::TCO_TMR, tmr | ticks);
        if self.read(tco::TCO_TMR) & tco::TMR_TICKS != ticks {
            return Err(Error::new("the watchdog's timer doesn't take its ticks"));
        }
        self.write(tco::TCO1_STS, tco::TIMEOUT);
        // BOOT_STS clears only once SECOND_TO_STS has, so they take two writes, as in iTCO_wdt.
        self.write(tco::TCO2_STS, tco::SECOND_TO_STS);
        self.write(tco::TCO2_STS, tco::BOOT_STS);
        let gcs = self.location.gcs as *mut u32;
        // SAFETY: GCS is the chipset's register, in the root complex's register block that the
        // bridge's RCBA enables, which the identity map covers. Clearing NO_REBOOT changes only
        // whether the TCO's second timeout resets the machine.
        let gcs = unsafe {
            gcs.write_volatile(gcs.read_volatile() & !tco::NO_REBOOT);
            gcs.read_volatile()
        };
        if gcs & tco::NO_REBOOT != 0 {
            return Err(Error::new(
                "the firmware keeps the watchdog from resetting the machine (GCS's NO_REBOOT)",
            ));
        }
        self.write(tco::TCO_RLD, 1);
        self.write(tco::TCO1_CNT, self.read(tco::TCO1_CNT) & !tco::TMR_HLT);
        if self.read(tco::TCO1_CNT) & tco::TMR_HLT != 0 {
            return Err(Error::new("the watchdog's timer doesn't start"));
        }
        Ok(())
    }

    /// The record's readings of TCO1_CNT, TCO_TMR, and GCS as they are now: each register by its
    /// offset here, beside its index in the record.
    fn readings(&self) -> [Reading; 3] {
        let port = |index, offset| Reading {
            space: Reading::TCO,
            index,
            value: u64::from(self.read(offset)),
        };
        [
            port(record::TCO1_CNT, tco::TCO1_CNT),
            port(record::TCO_TMR, tco::TCO_TMR),
            Reading {
                space: Reading::RCBA,
                index: record::GCS,
                value: u64::from(gcs(&self.location)),
            },
        ]
    }

    fn read(&self, offset: u16) -> u16 {
        read(self.location.base, offset)
    }

    fn write(&self, offset: u16, value: u16) {
        // SAFETY: the TCO's registers are I/O ports that only hvloader uses before hand-over, and
        // `arm` writes only the TCO's timer, its status, and its control.
        unsafe { port::write_u16(self.location.base + offset, value) }
    }
}

/// The TCO's register at `offset` from its registers' I/O base, `base`.
fn read(base: u16, offset: u16) -> u16 {
    // SAFETY: the TCO's registers are I/O ports that only hvloader uses before hand-over, and
    // reading them changes nothing.
    unsafe { port::read_u16(base + offset) }
}

/// GCS, of the root complex's register block at `location`.
fn gcs(location: &Location) -> u32 {
    // SAFETY: GCS is the chipset's register, in the root complex's register block that the bridge's
    // RCBA enables, which the identity map covers, and reading it changes nothing.
    unsafe { (location.gcs as *const u32).read_volatile() }
}
