// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's watchdog (`hvloader_core::tco`): the TCO's registers, through the ports.

use hv_intrinsics::port;
use hvloader_core::tco::{self, Location};

use crate::console::println;
use crate::error::{Error, Result};
use crate::pci;

/// The platform's watchdog of a boot under `[ladder]`: the TCO, if hvloader found one that it
/// knows.
pub struct Watchdog {
    tco: Result<Tco>,
}

/// A TCO, and its TCO1_STS, TCO2_STS, and TCO1_CNT as hvloader found them.
struct Tco {
    location: Location,
    status: [(u16, u16); 3],
}

impl Watchdog {
    /// Finds the TCO and reads its status before anything clears it, and logs whether its timer ran
    /// out a second time before this boot, which resets the machine unless NO_REBOOT is set.
    pub fn find() -> Self {
        let tco = Tco::find();
        match &tco {
            Ok(tco) => {
                let base = tco.location.base;
                println!("hvloader: the platform's watchdog is the ICH9 TCO at {base:#x}");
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
        Self { tco }
    }

    /// TCO1_STS, TCO2_STS, and TCO1_CNT, by their offsets from TCOBASE, as hvloader found them, if
    /// it found the TCO.
    pub fn status(&self) -> Option<[(u16, u16); 3]> {
        self.tco.as_ref().ok().map(|tco| tco.status)
    }
}

impl Tco {
    /// Finds the ICH9 LPC bridge's TCO, as the firmware set the bridge up, and reads its status.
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
        Ok(Self { location, status })
    }
}

/// The TCO's register at `offset` from its registers' I/O base, `base`.
fn read(base: u16, offset: u16) -> u16 {
    // SAFETY: the TCO's registers are I/O ports that only hvloader uses before hand-over, and
    // reading them changes nothing.
    unsafe { port::read_u16(base + offset) }
}
