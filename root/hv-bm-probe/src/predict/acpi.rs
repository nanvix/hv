// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The ACPI checks that hv runs at boot, run by hv-acpi's own code over the ACPI regions that the
//! probe reads, as hv reads them: the boot lookup of the tables that hv uses (`acpi-tables`), and
//! the sleep registers that the root's port policy must police (`acpi-sleep`). The survey's checks
//! and the root's view come later.

#[cfg(test)]
mod tests;

use anyhow::Result;
use hv_acpi::lookup;
use hv_acpi::sleep::controls;

use super::Prediction;
use crate::Ctx;
use crate::acpi::{self, Regions};

/// The checks that this area predicts, in hv's order.
pub const IDS: [&str; 2] = ["acpi-tables", "acpi-sleep"];

/// Why a check after a predicted stop has no prediction.
const STOPPED: &str = "hv stops before this check";

/// The predictions of `IDS`.
pub fn checks(ctx: &Ctx) -> Result<Vec<Prediction>> {
    let regions = Regions::read(ctx)?;
    let rsdp = match (&regions.error, acpi::rsdp_address(ctx)?) {
        (None, Some(rsdp)) => rsdp,
        (Some(error), _) => {
            return Ok(unknown(&format!("the probe read no ACPI regions: {error}")));
        }
        (None, None) => return Ok(unknown("UEFI's configuration table has no ACPI 2.0 RSDP")),
    };
    let tables = match lookup::tables(&regions, rsdp) {
        Ok(tables) => tables,
        Err(error) => {
            let refusal = Prediction::refuse(IDS[0], lookup::Refusal(error).to_string());
            return Ok(vec![refusal, Prediction::unknown(IDS[1], STOPPED)]);
        }
    };
    let listed = |found: bool| if found { "listed" } else { "not listed" };
    let found = format!(
        "the MADT is listed, the FADT {}, the HPET {}, and the DMAR {}",
        listed(tables.fadt.is_some()),
        listed(tables.hpet.is_some()),
        listed(tables.dmar.is_some()),
    );
    let sleep = match tables
        .fadt
        .as_ref()
        .map(|fadt| controls::find(&regions, fadt))
    {
        None => Prediction::pass(IDS[1], "no FADT, so no sleep register"),
        Some(Ok(controls)) if controls.s5.is_some() => Prediction::pass(
            IDS[1],
            "the DSDT's \\_S5_ lets the root turn the machine off",
        ),
        Some(Ok(_)) => Prediction::pass(
            IDS[1],
            "hv reads no S5 sleep types from the DSDT, so it drops every sleep request",
        ),
        Some(Err(refusal)) => Prediction::refuse(IDS[1], refusal.to_string()),
    };
    Ok(vec![Prediction::pass(IDS[0], found), sleep])
}

/// `IDS`, all `unknown`, for the reason `why`.
fn unknown(why: &str) -> Vec<Prediction> {
    IDS.iter().map(|&id| Prediction::unknown(id, why)).collect()
}
