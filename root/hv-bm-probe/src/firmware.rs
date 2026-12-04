// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The firmware, from what Linux reads of it: SMBIOS's BIOS information (type 0) alone, which names
//! the firmware but nothing of the machine's own identity, unlike the system, board, and chassis
//! information (types 1 to 3) with their serial numbers and UUIDs, which the probe never reads;
//! whether the machine booted through UEFI, with Secure Boot on; and the TPM, if Linux found one.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use anyhow::Result;
use serde::Serialize;

use crate::Ctx;
use crate::sys;

/// The SMBIOS type 0 fields that Linux reports, each as `/sys/class/dmi/id/bios_<field>`.
const BIOS: [&str; 4] = ["vendor", "version", "date", "release"];

/// UEFI's SecureBoot variable: its attributes (4 bytes), then 1 if Secure Boot is on, or 0.
const SECURE_BOOT: &str =
    "/sys/firmware/efi/efivars/SecureBoot-8be4df61-93ca-11d2-aa0d-00e098032b8c";

/// The first TPM that Linux found.
const TPM: &str = "/sys/class/tpm/tpm0";

#[derive(Serialize)]
struct Firmware {
    /// The SMBIOS type 0 fields that Linux reports.
    bios: BTreeMap<&'static str, String>,
    /// Whether the machine booted through UEFI.
    uefi: bool,
    /// Whether Secure Boot is on; `None` without the SecureBoot variable.
    secure_boot: Option<bool>,
    /// The TPM's major version, or "unknown" if Linux doesn't say; `None` without a TPM.
    tpm: Option<String>,
}

/// Writes firmware.json. What the machine doesn't have is left out, or null.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let root = &ctx.root;
    let field = |field| sys::text(root, &format!("/sys/class/dmi/id/bios_{field}")).ok();
    let bios = (BIOS.into_iter())
        .filter_map(|name| Some((name, field(name)?)))
        .collect();
    let secure_boot =
        (sys::read(root, SECURE_BOOT).ok()).and_then(|variable| variable.get(4).map(|&on| on == 1));
    let version = || sys::text(root, &format!("{TPM}/tpm_version_major"));
    let tpm =
        (sys::path(root, TPM).exists()).then(|| version().unwrap_or_else(|_| "unknown".to_owned()));
    let firmware = Firmware {
        bios,
        uefi: sys::path(root, "/sys/firmware/efi").is_dir(),
        secure_boot,
        tpm,
    };
    ctx.out.json("firmware.json", &firmware)
}
