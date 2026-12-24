// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The ACPI checks that hv runs at boot, run by hv's own code over the ACPI regions that the probe
//! reads, as hv reads them, and over the bootstrap processor's CPUID, in hv's order: the boot
//! lookup of the tables that hv uses (`acpi-tables`); the survey of the CPUs (`survey-smt`,
//! `survey-cpus`) and of the timers that calibrate the TSC (`survey-tsc`); the chipset, which decides
//! where the FADT's sleep registers are (`locks-chipset`), and which hv checks only where the
//! firmware lists no IVRS; the sleep registers that the root's port policy must police
//! (`acpi-sleep`); and the root's ACPI view (`acpi-root-view`). The bootstrap processor is the one
//! that firmware boots, and hvloader and Linux with it: Linux's CPU 0.

#[cfg(test)]
mod tests;

use anyhow::{Context, Result};
use hv_acpi::fadt::{self, Fadt};
use hv_acpi::hpet::Hpet;
use hv_acpi::lookup::{self, Tables};
use hv_acpi::root_view::reserved::{self, Reserved, ReservedKind};
use hv_acpi::root_view::{self, AcpiMemory, RootView};
use hv_acpi::rsdp::Rsdp;
use hv_acpi::rsdt::Rsdt;
use hv_acpi::sleep::controls;
use hv_acpi::xsdt::Xsdt;
use hv_boot::linux::NoRoot;
use hv_boot::locks::chipset;
use hv_smp::topology::{MAX_CPUS, More};
use hv_smp::tsc::{self, Reported, Uncalibrated};

use super::{Cpus, Prediction, STOPPED, cpus_of};
use crate::Ctx;
use crate::acpi::{self, Regions};
use crate::sys;

/// The checks that this area predicts, in hv's order.
pub const IDS: [&str; 7] = [
    "acpi-tables",
    "survey-smt",
    "survey-cpus",
    "survey-tsc",
    "locks-chipset",
    "acpi-sleep",
    "acpi-root-view",
];

/// The chipset's bridge, P2SB, and the power-management controller, as Linux lists them.
const BRIDGE: &str = "/sys/bus/pci/devices/0000:00:1f.0/config";
const P2SB: &str = "/sys/bus/pci/devices/0000:00:1f.1";
const PMC: &str = "/sys/bus/pci/devices/0000:00:1f.2";

/// The most bytes of the tables that the root tables list that the probe lets hv's code check. Each
/// lookup checks every table that the root table lists before the one it seeks, so a root table
/// that lists a large table many times, or itself, could keep the probe busy for hours.
const LISTED_BUDGET: u64 = 64 << 20;

/// Where the probe builds the root's view. hv's layout puts it in RAM below 4 GiB, where the RSDT's
/// addresses reach it, at a place that only hv's boot knows.
const VIEW_BASE: u64 = 0x1000_0000;

/// The predictions of `IDS`.
pub fn checks(ctx: &Ctx) -> Result<Vec<Prediction>> {
    let (regions, rsdp) = match lookup_inputs(ctx)? {
        Ok(inputs) => inputs,
        Err(why) => return Ok(unknown(&why)),
    };
    let tables = match lookup::tables(&regions, rsdp) {
        Ok(tables) => tables,
        Err(error) => {
            let refusal = Prediction::refuse(IDS[0], lookup::Refusal(error).to_string());
            return Ok(stopped(vec![refusal]));
        }
    };
    let mut predictions = vec![Prediction::pass(IDS[0], found(&tables))];
    let cpus = cpus_of(ctx, &tables.madt)?;
    let roots: Option<Vec<u32>> =
        (cpus.ids.as_ref()).map(|ids| ids.iter().copied().filter(|&id| cpus.root(id)).collect());
    let survey = [
        smt(&cpus),
        processors(&cpus, roots.as_deref()),
        calibration(ctx, &tables)?,
    ];
    let platform = [chipset(ctx, &tables), sleep(&regions, &tables)];
    for prediction in survey.into_iter().chain(platform) {
        let stops = prediction.stops_hv();
        predictions.push(prediction);
        if stops {
            return Ok(stopped(predictions));
        }
    }
    predictions.push(match &roots {
        Some(roots) => view(&regions, rsdp, tables.dmar, tables.ivrs, roots),
        None => Prediction::unknown(IDS[6], cpus.unlisted()),
    });
    Ok(predictions)
}

/// The ACPI regions and the RSDP's address over which the probe runs hv's boot lookup, or why it
/// doesn't: it read no regions, UEFI gives no RSDP, or the root tables list more bytes of tables
/// than `LISTED_BUDGET`.
pub fn lookup_inputs(ctx: &Ctx) -> Result<std::result::Result<(Regions, u64), String>> {
    let regions = Regions::read(ctx)?;
    let rsdp = match (&regions.error, acpi::rsdp_address(ctx)?) {
        (None, Some(rsdp)) => rsdp,
        (Some(error), _) => return Ok(Err(format!("the probe read no ACPI regions: {error}"))),
        (None, None) => {
            return Ok(Err(
                "UEFI's configuration table has no ACPI 2.0 RSDP".to_owned()
            ));
        }
    };
    let listed = listed_bytes(&regions, rsdp);
    if listed > LISTED_BUDGET {
        let why =
            format!("the root table lists {listed} bytes of tables, more than the probe checks");
        return Ok(Err(why));
    }
    Ok(Ok((regions, rsdp)))
}

/// Which of the tables that hv looks up the firmware lists.
fn found(tables: &Tables) -> String {
    let listed = |found: bool| if found { "listed" } else { "not listed" };
    format!(
        "the MADT and the FADT are listed, the HPET {}, the DMAR {}, the IVRS {}, and the MCFG {}",
        listed(tables.hpet.is_some()),
        listed(tables.dmar.is_some()),
        listed(tables.ivrs.is_some()),
        listed(tables.mcfg.is_some()),
    )
}

/// `survey-smt`: CPUID gives the SMT level, and doesn't contradict itself on it.
fn smt(cpus: &Cpus) -> Prediction {
    match cpus.thread_bits {
        Ok(bits) => Prediction::pass(IDS[1], format!("a core's threads take {bits} ID bits")),
        Err(why) => Prediction::refuse(IDS[1], why.to_string()),
    }
}

/// `survey-cpus`: the MADT lists no more processors than hv runs on, `roots` of them root vCPUs
/// with SMT off.
fn processors(cpus: &Cpus, roots: Option<&[u32]>) -> Prediction {
    let (Some(ids), Some(roots)) = (&cpus.ids, roots) else {
        return Prediction::unknown(IDS[2], cpus.unlisted());
    };
    let (count, roots) = (ids.len(), roots.len());
    match cpus.more {
        0 => Prediction::pass(
            IDS[2],
            format!("hv runs on {count} CPUs, roots on {roots} with SMT off"),
        ),
        more => Prediction::refuse(
            IDS[2],
            More {
                more,
                max: MAX_CPUS,
            }
            .to_string(),
        ),
    }
}

/// `survey-tsc`: CPUID gives the TSC's frequency, or hv measures it against the PM timer or the
/// HPET, whose registers must be where `Hpet::registers` takes them. Only hv's boot shows whether a
/// timer counts, and only hvloader's record whether the entry identity map holds the HPET's
/// registers, so a measurement is `unknown`, unless CPUID gives a nominal frequency, which hv takes
/// where no measurement agrees with it.
fn calibration(ctx: &Ctx, tables: &Tables) -> Result<Prediction> {
    let leaf = |leaf: u32| {
        (ctx.cpu.cpuid(0, leaf, 0))
            .with_context(|| format!("failed to read CPUID leaf {leaf:#x} on CPU 0"))
    };
    // `from_cpuid` takes zeros for a leaf past the maximum, which holds another leaf's values.
    let max = leaf(0)?[0];
    let up_to = |n: u32| if max >= n { leaf(n) } else { Ok([0; 4]) };
    let ([denominator, numerator, crystal_hz, _], base) = (up_to(0x15)?, up_to(0x16)?);
    let nominal = match tsc::from_cpuid(denominator, numerator, crystal_hz, base[0]) {
        Reported::Exact(hz) => {
            return Ok(Prediction::pass(
                IDS[3],
                format!("CPUID gives the TSC's frequency, {hz} Hz"),
            ));
        }
        Reported::Nominal(hz) => Some(hz),
        Reported::Nothing => None,
    };
    let pm_timer = tables.fadt.pm_timer();
    let hpet = tables.hpet.as_ref().and_then(Hpet::registers);
    let measured = if let Some(timer) = pm_timer {
        let port = timer.port;
        format!("hv measures the TSC against the PM timer at port {port:#x}")
    } else if let Some(registers) = hpet {
        format!(
            "hv measures the TSC against the HPET at {registers:#x}, if the entry identity map \
             holds its registers"
        )
    } else {
        return Ok(match nominal {
            Some(hz) => Prediction::pass(
                IDS[3],
                format!("hv takes CPUID's base frequency for the TSC's, {hz} Hz"),
            ),
            None => Prediction::refuse(IDS[3], Uncalibrated.to_string()),
        });
    };
    Ok(match nominal {
        Some(hz) => Prediction::pass(
            IDS[3],
            format!("{measured}, or else takes CPUID's base frequency, {hz} Hz"),
        ),
        None => Prediction::unknown(IDS[3], measured),
    })
}

/// `locks-chipset`: hv knows the chipset, and can keep the root from moving the ports of the FADT's
/// sleep registers there. Only hv's boot reads P2SB, which it takes out of hiding, and DMI's
/// registers in P2SB's memory range, so the probe decides only a chipset that hv doesn't know, and
/// says which of the two functions that hv hides Linux sees. Where Linux gives no IDs of the bridge,
/// it can't tell. hv refuses firmware that lists both a DMAR and an IVRS, or neither, before it gets
/// here.
fn chipset(ctx: &Ctx, tables: &Tables) -> Prediction {
    match (&tables.dmar, &tables.ivrs) {
        (Some(_), None) => {}
        (None, Some(_)) => return Prediction::pass(IDS[4], "hv checks no chipset with AMD-Vi"),
        _ => return Prediction::unknown(IDS[4], STOPPED),
    }
    let config = match sys::read(&ctx.root, BRIDGE) {
        Ok(config) => config.unwrap_or_default(),
        Err(error) => return Prediction::unknown(IDS[4], format!("{error:#}")),
    };
    let Some(&ids) = config.first_chunk() else {
        return Prediction::unknown(IDS[4], format!("Linux gives no IDs at {BRIDGE}"));
    };
    let ids = u32::from_le_bytes(ids);
    if let Err(refusal) = chipset::known(ids) {
        return Prediction::refuse(IDS[4], format!("hv refuses to start: {refusal}"));
    }
    let shown = |function| match sys::exists(&ctx.root, function) {
        Ok(true) => "shows",
        Ok(false) => "is hidden",
        Err(_) => "can't be looked up",
    };
    let (bridge, p2sb, pmc) = (ids >> 16, shown(P2SB), shown(PMC));
    Prediction::unknown(
        IDS[4],
        format!(
            "hv knows chipset {bridge:04x}, but only its boot reads the rest; to Linux, 00:1f.1 \
             (P2SB) {p2sb}, and 00:1f.2 (PMC) {pmc}"
        ),
    )
}

/// `acpi-sleep`: hv can police every sleep register that the FADT names.
fn sleep(regions: &Regions, tables: &Tables) -> Prediction {
    match controls::find(regions, &tables.fadt) {
        Ok(controls) if controls.s5.is_some() => {
            Prediction::pass(IDS[5], "hv reads S5 sleep types from the DSDT's \\_S5_")
        }
        Ok(_) => Prediction::pass(
            IDS[5],
            "hv reads no S5 sleep types from the DSDT, so it drops every sleep request",
        ),
        Err(refusal) => Prediction::refuse(IDS[5], refusal.to_string()),
    }
}

/// `acpi-root-view`: hv builds the root's view for the root vCPUs `roots`, those that hv runs with
/// SMT off, as `hv/src/linux.rs` does, and reserves its pages, the DMAR's RMRRs, and the IVRS's
/// IVMD ranges. hv's other reasons to run no root, the root kernel's image and the e820 map's size
/// and layout, aren't the firmware's and aren't predicted.
fn view(
    regions: &Regions,
    rsdp: u64,
    dmar: Option<&[u8]>,
    ivrs: Option<&[u8]>,
    roots: &[u32],
) -> Prediction {
    let build = || -> Result<RootView, hv_acpi::Error> {
        let len = root_view::max_len(regions, rsdp, false)?;
        if len > u64::from(u32::MAX) {
            return Err(hv_acpi::Error::Space);
        }
        let mut out = vec![0; len as usize];
        root_view::build(regions, rsdp, roots, None, &mut out, VIEW_BASE)
    };
    // hv's room for the reserved ranges, `ranges` in `hv/src/linux.rs`: one per RMRR, which takes
    // 24 bytes of the DMAR or more (hv's `RMRR_LEN`), one per IVMD, which takes 32 bytes of the
    // IVRS or more (`IVMD_LEN`), and two for the view and the EFI tables.
    let empty = Reserved {
        start: 0,
        end: 0,
        kind: ReservedKind::Rmrr,
    };
    let ranges = dmar.map_or(0, <[u8]>::len) / 24 + ivrs.map_or(0, <[u8]>::len) / 32 + 2;
    let mut kept = vec![empty; ranges];
    match build().and_then(|view| reserved::reserved(dmar, ivrs, &view, &mut kept)) {
        Ok(_) => Prediction::pass(
            IDS[6],
            format!("hv builds it for {} root vCPUs with SMT off", roots.len()),
        ),
        Err(error) => Prediction::refuse(IDS[6], NoRoot(root_view::Refusal(error)).to_string()),
    }
}

/// `predictions`, then `unknown` for the rest of `IDS`, since hv stops before them.
fn stopped(mut predictions: Vec<Prediction>) -> Vec<Prediction> {
    let rest = IDS[predictions.len()..].iter();
    predictions.extend(rest.map(|&id| Prediction::unknown(id, STOPPED)));
    predictions
}

/// `IDS`, all `unknown`, for the reason `why`.
fn unknown(why: &str) -> Vec<Prediction> {
    IDS.iter().map(|&id| Prediction::unknown(id, why)).collect()
}

/// How many bytes of the tables that the RSDP's root tables list, and of the DSDTs that their FADTs
/// name, hv's code checksums at most for each table that it seeks: it checks every table listed
/// before the one it seeks, and the root's view checks each FADT's DSDT through both of its fields
/// (`root_view::fadt::check`). It counts by the headers' lengths, the tables that lie whole in the
/// regions, and stops past `LISTED_BUDGET`.
fn listed_bytes(regions: &Regions, rsdp: u64) -> u64 {
    let Some(rsdp) = regions
        .bytes_at(rsdp)
        .and_then(|bytes| Rsdp::parse(bytes).ok())
    else {
        return 0;
    };
    let length = |address: u64| {
        let bytes = regions.bytes_at(address)?;
        let length = u64::from(u32::from_le_bytes(bytes.get(4..8)?.try_into().ok()?));
        (length <= bytes.len() as u64).then_some(length)
    };
    let dsdt = |address: u64| {
        if address == 0 {
            0
        } else {
            length(address).unwrap_or(0)
        }
    };
    let work = |address: u64| {
        let length = length(address)?;
        let bytes = &regions.bytes_at(address)?[..length as usize];
        let targets = match bytes
            .starts_with(&fadt::SIGNATURE)
            .then(|| Fadt::parse(bytes))
        {
            Some(Ok(f)) => dsdt(u64::from(f.dsdt)) + dsdt(f.x_dsdt.unwrap_or(0)),
            _ => 0,
        };
        Some(length.saturating_add(targets))
    };
    let sum = |entries: &mut dyn Iterator<Item = u64>| {
        let mut total = 0u64;
        for bytes in entries.filter_map(&work) {
            total = total.saturating_add(bytes);
            if total > LISTED_BUDGET {
                break;
            }
        }
        total
    };
    let xsdt = (rsdp.xsdt_address.filter(|&xsdt| xsdt != 0))
        .and_then(|xsdt| root_view::table(regions, xsdt).and_then(Xsdt::parse).ok());
    let rsdt = root_view::table(regions, u64::from(rsdp.rsdt_address)).and_then(Rsdt::parse);
    let xsdt = xsdt.map_or(0, |xsdt| sum(&mut xsdt.entries()));
    xsdt.saturating_add(rsdt.map_or(0, |rsdt| sum(&mut rsdt.entries())))
}
