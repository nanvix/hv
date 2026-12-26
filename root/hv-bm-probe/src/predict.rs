// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The probe's predictions, predict.json and predict.txt: hv's refusal checks, in the order that hv
//! runs them (docs/bare-metal.md, "The probe's predictions"). Each area runs hv's own code on what
//! it reads of the machine, and takes each refusal's message from the library through which hv
//! logs it, so that a prediction's line is exactly hv's. A check that no area predicts is
//! `unknown`.

mod acpi;
mod cpus;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::fmt::Write;

use anyhow::{Context, Result};
use hv_acpi::madt::Madt;
use hv_smp::topology::{self, Leaves, Level, MAX_CPUS, UnknownTopology};
use serde::Serialize;

use crate::Ctx;

/// The detail of a check that only hvloader's record decides: the replay's (docs/bare-metal.md).
const REPLAY: &str = "the replay decides";

/// The detail of a check that no area predicts yet.
const LATER: &str = "not predicted yet";

/// The detail of a check after one at which an area predicts that hv stops.
pub const STOPPED: &str = "hv stops before this check";

/// hv's refusal checks, in the order that hv runs them (docs/bare-metal.md, "Check ids"), each
/// with whether its refusal stops hv, and why it's `unknown` if no area predicts it.
const CHECKS: [(&str, bool, &str); 29] = [
    ("bootinfo", true, REPLAY),
    ("locks-host-bridge", true, REPLAY),
    ("locks-closed", true, REPLAY),
    ("locks-smrr-tseg", true, REPLAY),
    ("acpi-tables", true, LATER),
    ("acpi-wsmt", true, LATER),
    ("survey-smt", false, LATER),
    ("survey-cpus", true, LATER),
    ("survey-tsc", true, LATER),
    ("dmar-present", true, REPLAY),
    ("dmar-table", true, REPLAY),
    ("dmar-units", true, REPLAY),
    ("dmar-unit-count", true, REPLAY),
    ("dmar-unit-window", true, REPLAY),
    ("dmar-own-units", true, REPLAY),
    ("acpi-sleep", true, LATER),
    ("frame-table", true, REPLAY),
    ("x2apic", true, LATER),
    ("vtd-pool-reach", true, REPLAY),
    ("vtd-clflush", true, REPLAY),
    ("vtd-units", true, REPLAY),
    ("vtd-domain-pool", true, REPLAY),
    ("vtd-takeover", true, REPLAY),
    ("root-mtrrs", true, REPLAY),
    ("root-maxphyaddr", true, REPLAY),
    ("root-ept", true, REPLAY),
    ("acpi-root-view", false, LATER),
    ("locks-smrr-cpus", true, LATER),
    ("mitigations", true, LATER),
];

/// An area of checks: its predictions, and the ids that it predicts, which are `unknown` if it
/// fails.
type Area = (fn(&Ctx) -> Result<Vec<Prediction>>, &'static [&'static str]);

/// The areas.
const AREAS: [(&str, Area); 2] = [
    ("acpi", (acpi::checks, &acpi::IDS)),
    ("cpus", (cpus::checks, &cpus::IDS)),
];

/// A check's predicted outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    /// hv passes the check.
    Pass,
    /// hv refuses at the check, and logs the prediction's message.
    Refuse,
    /// The probe can't tell, for the prediction's detail.
    Unknown,
}

/// A check's prediction, as predict.json lists it.
#[derive(Debug, PartialEq, Serialize)]
pub struct Prediction {
    pub id: &'static str,
    pub verdict: Verdict,
    /// Whether the check's refusal stops hv: hv runs on after only a few, such as the root's view.
    pub stops: bool,
    /// The line that hv logs after `hv: error: `, if it refuses.
    pub message: Option<String>,
    pub detail: Option<String>,
}

impl Prediction {
    fn new(
        id: &'static str,
        verdict: Verdict,
        message: Option<String>,
        detail: Option<String>,
    ) -> Self {
        let stops = CHECKS
            .iter()
            .find(|check| check.0 == id)
            .map(|check| check.1);
        let stops = stops.unwrap_or_else(|| panic!("{id} isn't one of hv's checks"));
        Prediction {
            id,
            verdict,
            stops,
            message,
            detail,
        }
    }

    /// hv passes the check `id`.
    pub fn pass(id: &'static str, detail: impl Into<String>) -> Self {
        Self::new(id, Verdict::Pass, None, Some(detail.into()))
    }

    /// hv refuses at the check `id`, and logs `message`.
    pub fn refuse(id: &'static str, message: String) -> Self {
        Self::new(id, Verdict::Refuse, Some(message), None)
    }

    /// The probe can't tell whether hv passes the check `id`, for the reason `detail`.
    pub fn unknown(id: &'static str, detail: impl Into<String>) -> Self {
        Self::new(id, Verdict::Unknown, None, Some(detail.into()))
    }

    /// Whether hv stops here: it refuses, at a check whose refusal stops it.
    pub fn stops_hv(&self) -> bool {
        self.stops && self.verdict == Verdict::Refuse
    }
}

/// The most enabled processors that the probe lists as hv does. Past its room, hv's list checks
/// each processor against those before it, which takes time quadratic in them, and firmware lists
/// a few thousand at most.
pub const MAX_PROCESSORS: usize = 16384;

/// The CPUs that hv runs on, as hv's boot lists them (`hv_smp::topology::list`), from the MADT and
/// the bootstrap processor's CPUID: Linux's CPU 0, which firmware booted, as it boots hvloader.
pub struct Cpus {
    /// The CPUs' x2APIC IDs in hv's order: hv's CPU *i* is `ids[i]`, the bootstrap processor's
    /// first. `None` if the MADT lists more than `MAX_PROCESSORS` enabled processors.
    pub ids: Option<Vec<u32>>,
    /// The bootstrap processor's x2APIC ID.
    pub bsp: u32,
    /// The low ID bits that number a core's threads, if CPUID gives them, or why it doesn't.
    pub thread_bits: Result<u32, UnknownTopology>,
    /// How many more processors the MADT lists than hv runs on, once `ids` lists them.
    pub more: usize,
    /// How many enabled processors the MADT lists.
    pub processors: usize,
}

impl Cpus {
    /// Whether the CPU whose x2APIC ID is `id` runs a root vCPU with SMT off: no `hv.toml` that
    /// xtask writes on a ladder stick sets `smt`, and the probe reads none.
    pub fn root(&self, id: u32) -> bool {
        topology::runs_root_with(id, self.bsp, self.thread_bits.ok())
    }

    /// Why the probe predicts nothing that hv's list of CPUs decides, when it has no list.
    pub fn unlisted(&self) -> String {
        let processors = self.processors;
        format!("the MADT lists {processors} enabled processors, more than the probe lists")
    }
}

/// The CPUs that hv runs on, given the MADT that hv finds, `madt`.
pub fn cpus_of(ctx: &Ctx, madt: &Madt) -> Result<Cpus> {
    let leaf = |leaf: u32| {
        (ctx.cpu.cpuid(0, leaf, 0))
            .with_context(|| format!("failed to read CPUID leaf {leaf:#x} on CPU 0"))
    };
    let (max, leaf_1, leaf_0b) = (leaf(0)?[0], leaf(1)?, leaf(0xb)?);
    let level = |[eax, ebx, ecx, _]: [u32; 4]| Level { eax, ebx, ecx };
    let thread_bits = topology::thread_bits_from_cpuid(&Leaves {
        max_basic: max,
        max_extended: leaf(0x8000_0000)?[0],
        leaf_0b: level(leaf_0b),
        leaf_1f: level(leaf(0x1f)?),
        leaf_8000_0026: level(leaf(0x8000_0026)?),
    });
    let bsp = topology::apic_id_from_cpuid(max, leaf_0b[1], leaf_0b[3], leaf_1[1]);
    let processors: Vec<u32> = (madt.entries())
        .filter_map(|entry| entry.enabled_processor())
        .collect();
    let mut cpus = Cpus {
        ids: None,
        bsp,
        thread_bits,
        more: 0,
        processors: processors.len(),
    };
    if processors.len() <= MAX_PROCESSORS {
        let mut ids = vec![0; MAX_CPUS];
        let (count, more) = topology::list(&processors, bsp, thread_bits.ok(), &mut ids);
        ids.truncate(count);
        (cpus.ids, cpus.more) = (Some(ids), more);
    }
    Ok(cpus)
}

/// predict.json.
#[derive(Serialize)]
struct Predictions {
    checks: Vec<Prediction>,
    /// Whether every CPU can run children, or null if the probe can't tell.
    children_on_every_cpu: Option<bool>,
    /// The x2APIC IDs of the CPUs that can't.
    cpus_without_children: Vec<u32>,
}

/// Writes predict.json and predict.txt, with each area's predictions, even if an area fails: its
/// checks are then `unknown`, with why, and the collector fails after writing them. The same goes
/// for the CPUs that can run children, which are then null.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let mut predicted = BTreeMap::new();
    let mut failed = Vec::new();
    for (name, (checks, ids)) in AREAS {
        let predictions = checks(ctx).unwrap_or_else(|error| {
            let why = format!("the probe's {name} predictions failed: {error:#}");
            failed.push(why.clone());
            ids.iter()
                .map(|&id| Prediction::unknown(id, &why))
                .collect()
        });
        for prediction in predictions {
            predicted.insert(prediction.id, prediction);
        }
    }
    let checks: Vec<Prediction> = (CHECKS.iter())
        .map(|&(id, _, unpredicted)| {
            (predicted.remove(id)).unwrap_or_else(|| Prediction::unknown(id, unpredicted))
        })
        .collect();
    let mut text = String::new();
    for check in &checks {
        let verdict = serde_json::to_value(check.verdict)?;
        let message = check
            .message
            .as_deref()
            .map(|m| format!(" {m}"))
            .unwrap_or_default();
        writeln!(
            text,
            "{} {}{message}",
            check.id,
            verdict.as_str().unwrap_or_default()
        )?;
    }
    let (children_on_every_cpu, cpus_without_children) = match cpus::without_children(ctx) {
        Ok(without) => (Some(without.is_empty()), without),
        Err(error) => {
            failed.push(format!(
                "the probe's prediction of the CPUs that run children failed: {error:#}"
            ));
            (None, Vec::new())
        }
    };
    let predictions = Predictions {
        checks,
        children_on_every_cpu,
        cpus_without_children,
    };
    ctx.out.json("predict.json", &predictions)?;
    ctx.out.text("predict.txt", &text)?;
    anyhow::ensure!(failed.is_empty(), "{}", failed.join("; "));
    Ok(())
}
