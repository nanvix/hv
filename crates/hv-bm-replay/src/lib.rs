// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A host replay of hv's boot checks over hvloader's record of a boot on the test machine,
//! `bootinfo.bin` (docs/bare-metal.md). In hv's order, it runs hv's own verified checks on what
//! the record says that hv got, and gives each check's verdict under the report's name for it:
//! - `bootinfo`: BootInfo's magic and version, its validation with the memory map and the root's
//!   command line, and the sort of the memory map's regions;
//! - `locks-host-bridge`, `locks-closed`, and `locks-smrr-tseg`: the platform's lock bits, from
//!   the host bridge's configuration space and the bootstrap processor's MSRs;
//! - `dmar-present`, `dmar-table`, `dmar-units`, `dmar-unit-count`, and `dmar-unit-window`:
//!   hv-iommu's `dmar::take`, over the DMAR, its remapping units, and their registers;
//! - `dmar-own-units`: hv-boot's `units::check`, which compares the DMAR with the registers that
//!   place the processor's own units, on a host bridge that hv knows;
//! - `frame-table`: the frame table, over the physical addresses that CPUID gives, capped at the
//!   root EPT's width, which VMX discovery takes from the record's VMX readings;
//! - `vtd-pool-reach`, `vtd-clflush`, `vtd-units`, `vtd-domain-pool`, and `vtd-takeover`: VT-d's
//!   bring-up, with hv-iommu's checks over the record's readings of the units and their queues
//!   (`vtd`);
//! - `root-mtrrs`, `root-maxphyaddr`, and `root-ept`: hv-partition's checks of the processor's
//!   MTRRs and MAXPHYADDR for the root, whose EPT takes its tables from the boot pool, which the
//!   record doesn't show, so `root-ept` stays unknown;
//! - `mitigations`: hv-vp's check that the bootstrap processor has the fixes against speculation
//!   that it needs. The record doesn't show the other CPUs, so the check never passes.
//!
//! Once hv builds its frame table, the replay gives the table's census: each owner's frames, the
//! root's identity domain's bound, and the deposit pool's size.
//!
//! The record of a native boot has no BootInfo, so only the lock, DMAR, CLFLUSH, takeover, and
//! root checks decide there. The replay takes BootInfo's word for hv's link address and image
//! size, and the record's DMAR for the one that hv's ACPI lookup finds, and it leaves out the
//! checks that it can't replay yet: the other ACPI tables'. It also leaves out the one of the
//! chipset's switch for SMIs, which only a write shows to be locked.

mod vtd;

use std::cell::Cell;
use std::fmt;

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, UnsafeSettings};
use hv_bm_format::bootinfo::{Cpuid, Reading, Record, Tag};
use hv_boot::info::{self, BOOT_INFO_SIZE, IDENTITY_MIN, LOWER_HALF_END, Layout};
use hv_boot::locks::table::{BGSM, LOCKS, MSR_BIOS_DONE, TSEGMB};
use hv_boot::locks::units::{self, HOST_BRIDGE, IMAGING, Registers, WINDOW_BASE};
use hv_boot::locks::{self, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK, Refusal, Refused, Register};
use hv_boot::map::Kind;
use hv_boot::regions::{self, Region};
use hv_iommu::dmar::{self, Dmar};
use hv_mm::frames::{PoolSize, pool_size};
use hv_mm::table::FrameTable;
use hv_mm::table::iommu::register_bytes;
use hv_mm::table::platform;
use hv_partition::root::mtrr::{self, Mtrrs, variable_count};
use hv_vmx::caps::{Controls, Raw, discover};
use hv_vp::mitigation::{Enumerated, SpecCtrl, refusal};

/// The longest memory map or command line that hv reads (`validation.rs`'s `MAX_BYTES`).
const MAX_BYTES: u64 = 1 << 32;

/// The DMAR's checks, in the order of `dmar::take`'s refusals.
const DMAR_CHECKS: [&str; 5] = [
    "dmar-present",
    "dmar-table",
    "dmar-units",
    "dmar-unit-count",
    "dmar-unit-window",
];

/// The DMAR's comparison with the registers that place the processor's own units.
const OWN_UNITS: &str = "dmar-own-units";

/// The root's checks, in `root::build`'s order.
const ROOT_CHECKS: [&str; 3] = ["root-mtrrs", "root-maxphyaddr", "root-ept"];

/// VT-d's bring-up checks, in `vtd::start`'s order.
const VTD_CHECKS: [&str; 5] = [
    "vtd-pool-reach",
    "vtd-clflush",
    "vtd-units",
    "vtd-domain-pool",
    "vtd-takeover",
];

/// The widest guest-physical addresses, in bits, that the root's 4-level EPT translates
/// (`hv_ept::root::GPA_END`).
const EPT_BITS: u64 = 48;

/// CPUID.01H:EDX[12]: the processor has MTRRs.
const CPUID_MTRR: u32 = 1 << 12;

/// What the replay found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Replay {
    /// The checks, in hv's order, up to the first refusal, which stops hv.
    pub checks: Vec<Check>,
    /// What the replay took on trust, or left out, because the record doesn't show it, and what the
    /// registers read that place the processor's own VT-d units.
    pub notes: Vec<String>,
    /// The frame table's census, if hv builds its frame table.
    pub census: Option<Census>,
}

/// One of hv's boot checks, as the replay made it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Check {
    /// The check's name in the report (docs/bare-metal.md).
    pub id: &'static str,
    pub verdict: Verdict,
    /// Whether hv stops when the check refuses: all of these checks stop it, but the lock checks
    /// under hv.toml's unsafe_unlocked_platform, `dmar-own-units` under its
    /// unsafe_vtd_without_catch_all, and the mitigations' under its unsafe_missing_microcode, where
    /// hv only warns.
    pub stops: bool,
    /// The error line that hv logs when the check refuses, after its log's prefix: none when the
    /// check passes, when hv stops before its log starts, or when the record doesn't say which
    /// line hv logs.
    pub message: Option<String>,
    /// What the check found, or why the replay can't tell.
    pub detail: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass,
    Refuse,
    /// The record lacks what the check reads, or contradicts itself.
    Unknown,
}

/// How many of the frame table's frames each owner holds when hv boots, and what hv sizes by them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Census {
    /// The frames below the physical-address limit, which the table covers.
    pub frames: u64,
    /// The frames that have codes: the first 4 GiB, and the memory map's RAM and hv's regions.
    pub span: u64,
    pub hv: u64,
    pub root: u64,
    pub reserved: u64,
    /// The root's identity domain's bound (`FrameTable::domain_bound`): the domain maps the frames
    /// below it but hv's.
    pub bound: u64,
    /// The deposit pool's size (`frames::pool_size`), for the root's frames and BootInfo's deposit
    /// limit.
    pub pool: PoolSize,
}

/// Why a check doesn't pass.
#[derive(Clone)]
enum Fail {
    /// hv refuses: the line that it logs, if any, and what the check found.
    Refuse(Option<String>, Option<String>),
    /// The replay can't tell, for this reason.
    Unknown(String),
}

/// What BootInfo's check gives the later checks.
struct Boot {
    layout: Layout,
    regions: Vec<Region>,
    /// CPUID 80000008H:EAX.
    address_sizes: u32,
    deposit_limit: u64,
}

/// Replays hv's boot checks on `record`.
pub fn replay(record: &Record<'_>) -> Replay {
    let mut replay = Replay::default();
    if !record.complete() {
        replay.note("the record was cut short: the replay reads its whole sections");
    }
    let boot = replay.add("bootinfo", boot(record));
    if replay.stopped() {
        return replay;
    }
    if boot.is_some() {
        replay.note("hv's link address and image size: BootInfo's, unchecked against hv's build");
    }
    // The lock and DMAR checks read BootInfo's settings and entry identity map, which hv reads
    // once it has validated BootInfo.
    let info = record.boot_info().map(|(_, info)| info);
    replay.locks(record, info.as_ref());
    if replay.stopped() {
        return replay;
    }
    replay.note("not replayed: the ACPI tables other than the DMAR");
    let dmar = replay.dmar(record, info.as_ref());
    if replay.stopped() {
        return replay;
    }
    replay.own_units(record, info.as_ref(), dmar.as_ref());
    if replay.stopped() {
        return replay;
    }
    let table = match (&boot, &dmar) {
        (Some(boot), Some(dmar)) => frame_table(record, boot, dmar),
        _ => Err(Fail::Unknown(
            "it needs BootInfo's layout and the DMAR, which earlier checks didn't give".into(),
        )),
    };
    let table = replay.add("frame-table", table);
    replay.census = table.as_ref().map(|(_, census)| *census);
    if replay.stopped() {
        return replay;
    }
    replay.vtd(record, boot.as_ref(), dmar.as_ref(), table.as_ref());
    if replay.stopped() {
        return replay;
    }
    replay.root(record);
    if replay.stopped() {
        return replay;
    }
    replay.mitigations(record, info.as_ref());
    replay
}

impl Replay {
    /// VT-d's bring-up checks, as `vtd::start` makes them after the frame table, with BootInfo's
    /// boot pool (`boot`), what hv took from the DMAR (`dmar`), and the frame table (`table`), each
    /// if earlier checks gave it.
    fn vtd(
        &mut self,
        record: &Record<'_>,
        boot: Option<&Boot>,
        dmar: Option<&Dmar>,
        table: Option<&(FrameTable, Census)>,
    ) {
        let missing = |what: &str| {
            Fail::Unknown(format!("it needs {what}, which earlier checks didn't give"))
        };
        let reach = match (boot, dmar) {
            (Some(boot), Some(dmar)) => vtd::pool_reach(dmar, boot.layout.pool.end),
            // A width that reaches no frame refuses every pool, an empty one included.
            (None, Some(dmar)) => {
                vtd::pool_reach(dmar, 0).and(Err(missing("BootInfo's boot pool")))
            }
            _ => Err(missing("BootInfo's boot pool and the DMAR")),
        };
        self.add(VTD_CHECKS[0], reach);
        if self.stopped() {
            return;
        }
        let clflush = cpuid(record, 1, 0).and_then(|leaf| vtd::clflush(leaf.edx));
        self.add(VTD_CHECKS[1], clflush);
        if self.stopped() {
            return;
        }
        let units = dmar.map_or_else(|| Err(missing("the DMAR")), |dmar| vtd::read(record, dmar));
        // The frame table needs BootInfo, so it comes with BootInfo's boot pool.
        let built = boot.zip(table).map(|(boot, (table, census))| {
            (table, census.bound, vtd::Pool::new(boot.layout.pool, table))
        });
        let read = units.as_deref().map_err(Fail::clone);
        let fit = match (dmar, built) {
            (Some(dmar), Some((_, bound, pool))) => vtd::units(read.clone(), dmar, bound, pool),
            (Some(dmar), None) => {
                vtd::unbound(read.clone(), dmar).and(Err(missing("the frame table")))
            }
            _ => read.clone().and(Err(missing("the frame table"))),
        };
        self.add(VTD_CHECKS[2], fit);
        if self.stopped() {
            return;
        }
        let pool = match (dmar, built) {
            (Some(dmar), Some((table, bound, pool))) => {
                vtd::domain_pool(read, dmar, table, bound, pool)
            }
            _ => read.and(Err(missing("the frame table"))),
        };
        self.add(VTD_CHECKS[3], pool);
        if self.stopped() {
            return;
        }
        let takeover = units.and_then(|units| vtd::takeover(record, &units, built.is_some()));
        self.add(VTD_CHECKS[4], takeover);
    }

    /// The root's checks, as `root::build` makes them on the bootstrap processor before it builds
    /// the root's EPT, with hv-partition's checks of the MTRRs. hv runs no root, and none of
    /// them, if VMX discovery refuses the processor.
    fn root(&mut self, record: &Record<'_>) {
        let raw = match raw(record) {
            Ok(raw) => raw,
            Err(fail) => {
                for id in ROOT_CHECKS {
                    self.add::<()>(id, Err(fail.clone()));
                }
                return;
            }
        };
        if let Err(missing) = discover(&raw) {
            let detail = format!("hv runs no root: VMX lacks {missing:?}");
            for id in ROOT_CHECKS {
                self.add(id, Ok(((), Some(detail.clone()))));
            }
            return;
        }
        self.add(ROOT_CHECKS[0], variable_mtrrs(record));
        if self.stopped() {
            return;
        }
        // Whether `Mtrrs::new` refuses depends on MAXPHYADDR alone, not on the MTRRs' values.
        let maxphyaddr = u64::from(raw.cpuid_80000008_eax & 0xff);
        let shadow = Mtrrs::new(0, 0, [0; 11], [0; 32], maxphyaddr)
            .map(|_| ((), Some(format!("MAXPHYADDR is {maxphyaddr} bits"))))
            .map_err(|refusal| Fail::Refuse(Some(refusal.to_string()), None));
        self.add(ROOT_CHECKS[1], shadow);
        if self.stopped() {
            return;
        }
        // frames::table keeps the frame table within the root EPT's width, so only the boot pool
        // can refuse the EPT's tables.
        let why = "the root EPT's tables come from what the boot pool has left, which the record \
                   doesn't show";
        self.add::<()>(ROOT_CHECKS[2], Err(Fail::Unknown(why.into())));
    }

    /// The mitigations' check, as `mitigation::share` makes it of every CPU, of the bootstrap
    /// processor alone, which the record shows, under hv.toml's override in the record's BootInfo,
    /// `info`, if it has one.
    fn mitigations(&mut self, record: &Record<'_>, info: Option<&BootInfo>) {
        let flags = info.map_or(0, |info| info.unsafe_settings.flags);
        let allowed = flags & UnsafeSettings::MISSING_MICROCODE != 0;
        if allowed {
            self.note("hv.toml's unsafe_missing_microcode is set: hv only warns of missing fixes");
        }
        self.overridable("mitigations", fixes(record), allowed);
    }

    /// The platform's lock checks, as `locks::check` makes them on the bootstrap processor, from
    /// the record's readings of the host bridge and the MSRs, under hv.toml's override in the
    /// record's BootInfo, `info`, if it has one.
    fn locks(&mut self, record: &Record<'_>, info: Option<&BootInfo>) {
        let flags = info.map_or(0, |info| info.unsafe_settings.flags);
        let unlocked = flags & UnsafeSettings::UNLOCKED_PLATFORM != 0;
        if unlocked {
            self.note("hv.toml's unsafe_unlocked_platform is set: hv only warns about the locks");
        }
        let known = config(record, 0).and_then(|ids| {
            let (vendor, device) = (ids as u16, (ids >> 16) as u16);
            let detail = format!("host bridge {vendor:04x}:{device:04x}");
            match locks::check_known(vendor, device) {
                Ok(()) => Ok(((vendor, device), Some(detail))),
                Err(refusal) => {
                    let instead = "hv checks no lock of a host bridge that it doesn't know";
                    Err(locked(refusal, instead.into()))
                }
            }
        });
        // With an unknown host bridge, hv checks no lock, even under the override.
        let Some((vendor, device)) = self.overridable("locks-host-bridge", known, unlocked) else {
            return;
        };
        let closed = lock_values(record).and_then(|values| {
            let detail = format!("all {} of the table's locks closed", LOCKS.len());
            (locks::check_closed(vendor, device, &values))
                .map(|()| ((), Some(detail)))
                .map_err(|refusal| locked(refusal, format!("platform locks: {refusal}")))
        });
        self.overridable("locks-closed", closed, unlocked);
        if self.stopped() {
            return;
        }
        self.overridable("locks-smrr-tseg", smrr_tseg(record), unlocked);
    }

    /// Adds the check `id` with its `result`, whose refusal's detail says what hv does instead
    /// under hv.toml's override, `overridden`: it logs no error, and runs on.
    fn overridable<T>(
        &mut self,
        id: &'static str,
        result: Result<(T, Option<String>), Fail>,
        overridden: bool,
    ) -> Option<T> {
        let value = self.add(id, result);
        let refused = (self.checks.last_mut()).filter(|check| check.verdict == Verdict::Refuse);
        match (refused, overridden) {
            (Some(check), true) => {
                check.stops = false;
                check.message = None;
            }
            // A line that the record can't give keeps what the check found.
            (Some(check), false) if check.message.is_some() => check.detail = None,
            _ => {}
        }
        value
    }

    /// The DMAR's checks, as hv-iommu's `dmar::take` makes them for `vtd::parse`, with the
    /// settings and the entry identity map that the record's BootInfo, `info`, gives, if it has
    /// one. Returns what hv takes from the DMAR, if every check passes.
    fn dmar(&mut self, record: &Record<'_>, info: Option<&BootInfo>) -> Option<Dmar> {
        let flags = info.map_or(0, |info| info.unsafe_settings.flags);
        let without_catch_all = flags & UnsafeSettings::VTD_WITHOUT_CATCH_ALL != 0;
        if without_catch_all {
            self.note("hv.toml's unsafe_vtd_without_catch_all is set");
        }
        let table = record.section(Tag::DMAR);
        if table.is_none() && !record.complete() {
            let why = "the record was cut short, maybe before its DMAR";
            self.add::<()>(DMAR_CHECKS[0], Err(Fail::Unknown(why.into())));
            return None;
        }
        let [widest, narrowest] =
            entry_ends(info).map(|end| dmar::take(table, end, without_catch_all));
        let refused = widest.as_ref().err().copied();
        for (i, id) in DMAR_CHECKS.into_iter().enumerate() {
            let result = match (refused, &narrowest) {
                // hv refuses a unit with any valid map, but which one depends on where it ends.
                (Some(refusal), Err(first)) if i == step(refusal) && *first != refusal => {
                    let why = format!(
                        "which unit hv refuses depends on where the entry identity map ends, which \
                         the record doesn't say; with the narrowest, hv logs: {first}"
                    );
                    Err(Fail::Refuse(None, Some(why)))
                }
                (Some(refusal), _) if i == step(refusal) => {
                    Err(Fail::Refuse(Some(refusal.to_string()), None))
                }
                (None, Err(_)) if i == DMAR_CHECKS.len() - 1 => Err(Fail::Unknown(
                    "a unit lies above 4 GiB, and the entry identity map's end is BootInfo's"
                        .into(),
                )),
                _ if id == "dmar-units" => Ok(((), widest.as_ref().ok().map(described))),
                _ => Ok(((), None)),
            };
            self.add(id, result)?;
        }
        narrowest.ok()
    }

    /// The comparison of what hv took from the DMAR, `dmar`, if earlier checks gave it, with the
    /// registers that place the processor's own units, as `vtd::check_units` makes it, under
    /// hv.toml's override in the record's BootInfo, `info`, if it has one.
    fn own_units(&mut self, record: &Record<'_>, info: Option<&BootInfo>, dmar: Option<&Dmar>) {
        let flags = info.map_or(0, |info| info.unsafe_settings.flags);
        let compared = match dmar {
            Some(dmar) => own_units(record, info, dmar),
            None => {
                let why = "it needs the DMAR, which earlier checks didn't give";
                Err(Fail::Unknown(why.into()))
            }
        };
        let without_catch_all = flags & UnsafeSettings::VTD_WITHOUT_CATCH_ALL != 0;
        self.overridable(OWN_UNITS, compared, without_catch_all);
        // The readings tell a DMAR that leaves out a unit from registers that aren't what hv expects.
        let read = readings(record);
        if !read.is_empty() {
            self.note(&format!(
                "the registers that place the processor's own VT-d units: {read}"
            ));
        }
    }

    /// Adds the check `id` with its `result`, and returns what it gives if it passes.
    fn add<T>(&mut self, id: &'static str, result: Result<(T, Option<String>), Fail>) -> Option<T> {
        let (verdict, message, detail, value) = match result {
            Ok((value, detail)) => (Verdict::Pass, None, detail, Some(value)),
            Err(Fail::Refuse(message, detail)) => (Verdict::Refuse, message, detail, None),
            Err(Fail::Unknown(why)) => (Verdict::Unknown, None, Some(why), None),
        };
        self.checks.push(Check {
            id,
            verdict,
            stops: true,
            message,
            detail,
        });
        value
    }

    /// Whether a check refused, which stops hv.
    fn stopped(&self) -> bool {
        (self.checks.iter()).any(|check| check.verdict == Verdict::Refuse && check.stops)
    }

    fn note(&mut self, note: &str) {
        self.notes.push(note.into());
    }
}

/// BootInfo's check: hv's `main` checks its magic and version before its log starts, then
/// validates it (`validation::validate`), with the memory map and the command line that the
/// record holds where hv reads them, and sorts the map's regions (`validation::regions`).
fn boot(record: &Record<'_>) -> Result<(Boot, Option<String>), Fail> {
    let Some((address, info)) = record.boot_info() else {
        // A BootInfo of another size: hv reads this build's layout from its start, where the
        // magic, a `u64`, and the version, a `u32`, follow the record's address.
        let bytes = record.section(Tag::BOOT_INFO);
        let magic = (bytes.and_then(|bytes| bytes.get(8..16)))
            .and_then(|bytes| bytes.try_into().ok())
            .map(u64::from_le_bytes);
        let version = (bytes.and_then(|bytes| bytes.get(16..20)))
            .and_then(|bytes| bytes.try_into().ok())
            .map(u32::from_le_bytes);
        return Err(match (magic, version) {
            (Some(magic), Some(version))
                if (magic, version) != (BOOT_INFO_MAGIC, BOOT_INFO_VERSION) =>
            {
                stops_unlogged(magic, version)
            }
            (Some(_), Some(_)) => {
                Fail::Unknown("the record's BootInfo isn't its version's size".into())
            }
            _ if bytes.is_some() => Fail::Unknown("the record's BootInfo is cut short".into()),
            _ => Fail::Unknown("the record has no BootInfo, as on a native boot".into()),
        });
    };
    if info.magic != BOOT_INFO_MAGIC || info.version != BOOT_INFO_VERSION {
        return Err(stops_unlogged(info.magic, info.version));
    }
    // Validation's first check reads BootInfo alone, before what the record may lack.
    if info.size != BOOT_INFO_SIZE {
        return Err(invalid(info::Error::Header));
    }
    let address_sizes = cpuid(record, 0x8000_0008, 0)?.eax;
    let readable = info.entry.identity_end.min(LOWER_HALF_END);
    let map = info.memory_map;
    let recorded = record.memory_map().filter(|recorded| {
        (recorded.descriptor_size, recorded.descriptor_version)
            == (map.descriptor_size, map.descriptor_version)
    });
    let descriptors = recorded.map(|recorded| recorded.descriptors);
    let map_bytes = read(map.base, map.size, readable, descriptors, "memory map")?;
    let cmdline = info.root.cmdline;
    let recorded = record.section(Tag::CMDLINE);
    let length = cmdline.size.saturating_add(1);
    let cmdline = read(cmdline.base, length, readable, recorded, "command line");
    let limit = platform::frame_limit(address_sizes);
    let image = (info.entry.image_virt, info.hv.image.size);
    // Validation reads the command line last, and refuses an empty one: without the record's, the
    // checks before it still decide.
    let bytes = cmdline.as_ref().map_or(&[][..], |bytes| *bytes);
    let validated = info::validate(&info, address, map_bytes, bytes, limit, image.0, image.1);
    let layout = match (validated, cmdline) {
        (Ok(layout), Ok(_)) => layout,
        (Err(info::Error::Cmdline) | Ok(_), Err(unknown)) => return Err(unknown),
        (Err(reason), _) => return Err(invalid(reason)),
    };
    let size = map.descriptor_size;
    let empty = Region {
        start: 0,
        pages: 0,
        kind: Kind::Ram,
    };
    let mut regions = vec![empty; (map.size / u64::from(size)) as usize];
    let Some(count) = regions::sort(map_bytes, size, regions.len(), &mut regions) else {
        let line = "the memory map has more regions than descriptors";
        return Err(Fail::Refuse(Some(line.into()), None));
    };
    regions.truncate(count);
    let detail = format!("BootInfo at {address:#x}: {count} regions, frame limit {limit:#x}");
    let boot = Boot {
        layout,
        regions,
        address_sizes,
        deposit_limit: info.hv.deposit_limit,
    };
    Ok((boot, Some(detail)))
}

/// The frame table that `frames::table` builds, over the frames that CPUID 80000008H:EAX gives,
/// capped at the root EPT's width (`root::ept_width`), and from the regions that it needs
/// (`platform::needed`), with its census.
fn frame_table(
    record: &Record<'_>,
    boot: &Boot,
    dmar: &Dmar,
) -> Result<((FrameTable, Census), Option<String>), Fail> {
    let address_sizes = boot.address_sizes;
    let (address_sizes, ept) = match discover(&raw(record)?) {
        Ok(vmx) => {
            let width = vmx.offer().phys_width.min(EPT_BITS) as u32;
            let capped = (address_sizes & !0xff) | (address_sizes & 0xff).min(width);
            (capped, format!("root EPT: {width}-bit addresses"))
        }
        Err(missing) => (
            address_sizes,
            format!("root EPT: none, VMX lacks {missing:?}"),
        ),
    };
    let needed = platform::needed(&boot.regions, platform::frame_limit(address_sizes));
    let (regions, layout) = (&boot.regions[..needed], &boot.layout);
    let (rmrrs, units) = (&dmar.rmrrs, &dmar.windows);
    let table = FrameTable::from_platform(regions, layout, address_sizes, rmrrs, units, None)
        .map_err(|refusal| refuses(refusal.to_string()))?;
    let (frames, hv, root) = (table.frames(), table.hv_count(), table.root_count());
    let detail = format!("{ept}; frame table: {frames:#x} frames, {hv:#x} of them hv's");
    let census = Census {
        frames,
        span: table.span(),
        hv,
        root,
        reserved: frames - hv - root,
        bound: table.domain_bound(u64::from(dmar.haw) + 1, rmrrs),
        pool: pool_size(root, boot.deposit_limit),
    };
    Ok(((table, census), Some(detail)))
}

/// What hv reads of the `len` bytes at `base` (`validation.rs`'s `bytes`): nothing unless they all
/// lie below `readable`, and otherwise the bytes that the record holds, `recorded`, which must be
/// as many. hv reads no byte where `len` is 0, so the record needs none.
fn read<'a>(
    base: u64,
    len: u64,
    readable: u64,
    recorded: Option<&'a [u8]>,
    what: &str,
) -> Result<&'a [u8], Fail> {
    if base == 0 || len > MAX_BYTES || base.checked_add(len).is_none_or(|end| end > readable) {
        return Ok(&[]);
    }
    match recorded {
        _ if len == 0 => Ok(&[]),
        Some(bytes) if bytes.len() as u64 == len => Ok(bytes),
        _ => Err(Fail::Unknown(format!(
            "the record doesn't hold the {what} that BootInfo locates, {len:#x} bytes"
        ))),
    }
}

/// What VMX discovery reads (`hv_vmx::cpu::read_raw`), from the record's CPUID leaves and VMX
/// readings, under the same conditions: a leaf above the processor's maximum, and an MSR that
/// nothing enumerates, read as 0. hvloader reads every MSR that the processor enumerates, so one
/// that the record lacks is unknown: the record lost its VMX section, or an older hvloader wrote
/// it.
fn raw(record: &Record<'_>) -> Result<Raw, Fail> {
    let max_leaf = cpuid(record, 0, 0)?.eax;
    let max_extended = cpuid(record, 0x8000_0000, 0)?.eax;
    let enumerated = |present: bool, leaf: u32, subleaf: u32| {
        if present {
            cpuid(record, leaf, subleaf)
        } else {
            Ok(Cpuid::default())
        }
    };
    let cpuid_1_ecx = cpuid(record, 1, 0)?.ecx;
    let leaf7 = enumerated(max_leaf >= 7, 7, 0)?;
    let cpuid_7_1_eax = enumerated(max_leaf >= 7 && leaf7.eax >= 1, 7, 1)?.eax;
    let cpuid_80000001_edx = enumerated(max_extended >= 0x8000_0001, 0x8000_0001, 0)?.edx;
    let cpuid_80000008_eax = enumerated(max_extended >= 0x8000_0008, 0x8000_0008, 0)?.eax;
    let msr = |present: bool, index: u32| match record.reading(Tag::VMX, Reading::MSR, index) {
        _ if !present => Ok(0),
        Some(value) => Ok(value),
        None => Err(Fail::Unknown(format!(
            "the record lacks MSR {index:#x}, which the processor enumerates"
        ))),
    };
    let vmx = cpuid_1_ecx & 0x20 != 0;
    let basic = msr(vmx, 0x480)?;
    let controls = Controls {
        pinbased: msr(vmx, 0x481)?,
        procbased: msr(vmx, 0x482)?,
        exit: msr(vmx, 0x483)?,
        entry: msr(vmx, 0x484)?,
    };
    let has_true = basic & (1 << 55) != 0;
    let true_controls = Controls {
        pinbased: msr(has_true, 0x48d)?,
        procbased: msr(has_true, 0x48e)?,
        exit: msr(has_true, 0x48f)?,
        entry: msr(has_true, 0x490)?,
    };
    let procbased2 = msr(controls.procbased & (1 << 63) != 0, 0x48b)?;
    Ok(Raw {
        cpuid_1_ecx,
        cpuid_7_ebx: leaf7.ebx,
        cpuid_7_edx: leaf7.edx,
        cpuid_7_1_eax,
        cpuid_80000001_edx,
        cpuid_80000008_eax,
        tme_activate: msr(leaf7.ecx & 0x2000 != 0, 0x982)?,
        arch_capabilities: msr(leaf7.edx & 0x2000_0000 != 0, 0x10a)?,
        basic,
        controls,
        true_controls,
        procbased2,
        ept_vpid_cap: msr(procbased2 & 0x22_0000_0000 != 0, 0x48c)?,
        misc: msr(vmx, 0x485)?,
        cr0_fixed0: msr(vmx, 0x486)?,
        cr0_fixed1: msr(vmx, 0x487)?,
        cr4_fixed0: msr(vmx, 0x488)?,
        cr4_fixed1: msr(vmx, 0x489)?,
        // Only hv's own tries tell, and whether hv starts doesn't depend on it.
        debugctl_freezes: 0,
    })
}

/// Whether the bootstrap processor has the fixes against speculation that it needs, with hv-vp's
/// decision (`Enumerated::missing`) over what hv's `mitigation::enumerate` reads of it: hv refuses
/// where it's known to lack one. Otherwise the replay can't tell, since the record doesn't show the
/// other CPUs, nor, on AMD's, what hv's own writes tell it: whether IA32_PRED_CMD takes SBPB, and
/// whether the bits that hv sets in EFER, BP_CFG, and DE_CFG read back set. Both may also change
/// hv's line for this CPU: hv sets IBRS only if every CPU with IA32_SPEC_CTRL can hold it, and then
/// counts it for a CPU that lacks the MSR too, which runs no guest. So the replay gives that line
/// only where neither could.
fn fixes(record: &Record<'_>) -> Result<((), Option<String>), Fail> {
    let (max, max_extended) = (cpuid(record, 0, 0)?, cpuid(record, 0x8000_0000, 0)?.eax);
    let enumerated = |leaf: u32, subleaf: u32| {
        let last = if leaf < 0x8000_0000 {
            max.eax
        } else {
            max_extended
        };
        if leaf <= last {
            cpuid(record, leaf, subleaf)
        } else {
            Ok(Cpuid::default())
        }
    };
    let (leaf1, leaf7) = (enumerated(1, 0)?, enumerated(7, 0)?);
    let extended = enumerated(0x8000_0021, 0)?;
    let processor = |takes: bool| -> Result<Enumerated, Fail> {
        Ok(Enumerated {
            vendor: [max.ebx, max.edx, max.ecx],
            leaf1_eax: leaf1.eax,
            leaf1_ecx: leaf1.ecx,
            leaf7_edx: leaf7.edx,
            leaf7_2_edx: if leaf7.eax >= 2 {
                enumerated(7, 2)?.edx
            } else {
                0
            },
            arch_capabilities: raw(record)?.arch_capabilities,
            leaf8000_0008_ebx: enumerated(0x8000_0008, 0)?.ebx,
            leaf8000_0021_eax: extended.eax,
            leaf8000_0021_ecx: extended.ecx,
            sbpb: takes,
            bp_spec_reduce_set: takes,
            auto_ibrs_set: takes,
            lfence_set: takes,
        })
    };
    // What the processor lacks at least, with hv's writes and the other CPUs at their best, or else
    // at most.
    let missing = |best: bool| -> Result<_, Fail> {
        let processor = processor(best)?;
        let value = SpecCtrl::shared(&[processor]);
        let ibrs = best && (value.ibrs || !processor.has_spec_ctrl());
        let msr = value.msr || ibrs;
        Ok(processor.missing(SpecCtrl { msr, ibrs, ..value }))
    };
    let Some(gaps) = missing(true)? else {
        let why = "the bootstrap processor isn't known to lack a fix that it needs, but the record \
                   shows neither the other CPUs nor, on AMD's, what hv's own writes find";
        return Err(Fail::Unknown(why.into()));
    };
    let found = format!("the bootstrap processor lacks {gaps}");
    if missing(false)? == Some(gaps) {
        let line = refusal::Refused { cpu: 0, gaps }.to_string();
        return Err(Fail::Refuse(Some(line), Some(found)));
    }
    let found = format!("{found}, and maybe more, by the other CPUs or what hv's own writes find");
    Err(Fail::Refuse(None, Some(found)))
}

/// The record's CPUID entry for `leaf` and `subleaf`.
fn cpuid(record: &Record<'_>, leaf: u32, subleaf: u32) -> Result<Cpuid, Fail> {
    record.cpuid(leaf, subleaf).ok_or_else(|| {
        Fail::Unknown(format!(
            "the record has no CPUID leaf {leaf:#x}, subleaf {subleaf}"
        ))
    })
}

/// The DMAR's units and RMRRs, as hv logs them.
fn described(dmar: &Dmar) -> String {
    let units = dmar.units.iter().zip(&dmar.windows).map(|(unit, window)| {
        let (base, bytes) = (window.base, register_bytes(window.size));
        let (segment, flags) = (unit.segment, unit.flags);
        format!("VT-d unit at {base:#x}, {bytes:#x} bytes, segment {segment}, flags {flags:#x}")
    });
    let rmrrs = (dmar.rmrrs.iter()).map(|rmrr| {
        let (base, last) = (rmrr.base, rmrr.last);
        format!("DMAR reserves {base:#x}..={last:#x}")
    });
    units.chain(rmrrs).collect::<Vec<_>>().join("; ")
}

/// hv's stop before its log starts, when BootInfo has `magic` and `version`, which aren't this
/// build's.
fn stops_unlogged(magic: u64, version: u32) -> Fail {
    let why = if magic != BOOT_INFO_MAGIC {
        format!("hv stops before its log starts: BootInfo's magic is {magic:#x}")
    } else {
        format!(
            "hv stops before its log starts: BootInfo is version {version}, and hv reads version \
             {BOOT_INFO_VERSION}"
        )
    };
    Fail::Refuse(None, Some(why))
}

/// hv's stop on a BootInfo that validation finds invalid, for `reason`.
fn invalid(reason: info::Error) -> Fail {
    Fail::Refuse(Some(format!("BootInfo is invalid: {reason:?}")), None)
}

/// The check of `DMAR_CHECKS` that `dmar::take`'s `refusal` fails.
fn step(refusal: dmar::Refusal) -> usize {
    match refusal {
        dmar::Refusal::NoDmar => 0,
        dmar::Refusal::Table(_) => 1,
        dmar::Refusal::Units(_) => 2,
        dmar::Refusal::TooManyUnits => 3,
        dmar::Refusal::UnitBeyondIdentity { .. } => 4,
    }
}

/// hv's refusal to start, for `why`.
fn refuses(why: String) -> Fail {
    Fail::Refuse(Some(format!("hv refuses to start: {why}")), None)
}

/// hv's refusal on the platform's locks: its error line, and what it does `instead` under hv.toml's
/// override.
fn locked(refusal: Refusal, instead: String) -> Fail {
    Fail::Refuse(Some(Refused(refusal).to_string()), Some(instead))
}

/// The ends that the entry identity map may have, the widest and the narrowest. A native boot's
/// record, which has no BootInfo, `info`, doesn't say where it ends, but a valid BootInfo's covers
/// 4 GiB and stays in the lower half: what hv refuses with the widest, or takes with the narrowest,
/// it does with any.
fn entry_ends(info: Option<&BootInfo>) -> [u64; 2] {
    info.map_or([LOWER_HALF_END, IDENTITY_MIN], |info| {
        [info.entry.identity_end; 2]
    })
}

/// Compares `dmar`'s units with the registers that place the processor's own, which hvloader reads
/// on a host bridge that hv knows, as hv-boot's `units::check` does for hv.
fn own_units(
    record: &Record<'_>,
    info: Option<&BootInfo>,
    dmar: &Dmar,
) -> Result<((), Option<String>), Fail> {
    let ids = config(record, 0)?;
    if locks::check_known(ids as u16, (ids >> 16) as u16).is_err() {
        let why = "hv doesn't know the host bridge, so it doesn't compare its units";
        return Ok(((), Some(why.into())));
    }
    let bases: Vec<u64> = dmar.units.iter().map(|unit| unit.base).collect();
    let named = (record.section(Tag::DMAR)).and_then(|table| dmar::unit_of(table, IMAGING));
    let [widest, narrowest] = entry_ends(info).map(|end| {
        let regs = Recorded {
            record,
            end,
            lacks: Cell::new(None),
        };
        let compared = units::check(&regs, &bases, named);
        (compared, regs.lacks.get())
    });
    if let Some((space, index)) = widest.1 {
        let why = format!("the record lacks {}, which hv reads", place(space, index));
        return Err(Fail::Unknown(why));
    }
    match (widest.0, narrowest.0) {
        // hv refuses with any valid map, but which line it logs depends on where that one ends.
        (Err(wide), Err(narrow)) if wide != narrow => {
            let why = format!(
                "which line hv logs depends on where the entry identity map ends, which the record \
                 doesn't say; with the widest, hv logs: {}",
                Refused(wide)
            );
            Err(Fail::Refuse(None, Some(why)))
        }
        (Err(refusal), _) => Err(locked(refusal, format!("VT-d: {refusal}"))),
        (Ok(_), Err(_)) => Err(Fail::Unknown(
            "MCHBAR's window lies above 4 GiB, and the entry identity map's end is BootInfo's"
                .into(),
        )),
        (Ok(None), Ok(_)) => {
            let listed = "the DMAR lists the units of the processor's own devices";
            Ok(((), Some(listed.into())))
        }
        (Ok(Some(bar)), Ok(_)) => {
            let word = "so hv takes the DMAR's word on the imaging unit's VT-d unit";
            Ok(((), Some(format!("IPUVTDBAR reads {bar:#x}, {word}"))))
        }
    }
}

/// hv's reads of these registers (hv's `vtd::Platform`), from the record, with an entry identity
/// map that ends at `end`. `lacks` gets the first that the record lacks, by its space and index,
/// and the reads then return zeros.
struct Recorded<'a> {
    record: &'a Record<'a>,
    end: u64,
    lacks: Cell<Option<(u32, u32)>>,
}

impl Recorded<'_> {
    fn read(&self, tag: Tag, space: u32, index: u32) -> u64 {
        self.record.reading(tag, space, index).unwrap_or_else(|| {
            self.lacks.set(self.lacks.get().or(Some((space, index))));
            0
        })
    }
}

impl Registers for Recorded<'_> {
    fn end(&self) -> u64 {
        self.end
    }

    fn config(&self, function: u8, offset: u8) -> u32 {
        // A doubleword's reading holds 32 bits.
        if function == HOST_BRIDGE {
            self.read(Tag::LOCKS, Reading::HOST_BRIDGE, offset.into()) as u32
        } else {
            let index = Reading::config(function, offset);
            self.read(Tag::VTD_BASES, Reading::CONFIG, index) as u32
        }
    }

    fn memory(&self, address: u64) -> u64 {
        // `units::check` reads the window alone, from its base, a multiple of its size.
        let index = (address & !WINDOW_BASE) as u32;
        self.read(Tag::VTD_BASES, Reading::MCHBAR, index)
    }
}

/// The record's readings of these registers, for whoever reads the replay.
fn readings(record: &Record<'_>) -> String {
    let readings = (record
        .entries::<Reading>(Tag::VTD_BASES)
        .into_iter()
        .flatten())
    .map(|r| format!("{} reads {:#x}", place(r.space, r.index), r.value));
    readings.collect::<Vec<_>>().join(", ")
}

/// Where the register `index` in `space` is, for one of these.
fn place(space: u32, index: u32) -> String {
    let (device, function) = (index >> 11, index >> 8 & 7);
    match space {
        Reading::CONFIG => format!("00:{device:02x}.{function} + {:X}h", index & 0xff),
        Reading::MCHBAR => format!("MCHBAR + {index:X}h"),
        _ => format!("the host bridge's doubleword at {index:#x}"),
    }
}

/// SMRR's check (`locks.rs`'s `smrr`): the bootstrap processor's SMRR covers TSEG, which the host
/// bridge's TSEGMB and BGSM place.
fn smrr_tseg(record: &Record<'_>) -> Result<((), Option<String>), Fail> {
    let (tsegmb, bgsm) = (config(record, TSEGMB)?, config(record, BGSM)?);
    let base = lock_msr(record, IA32_SMRR_PHYSBASE)?;
    let mask = lock_msr(record, IA32_SMRR_PHYSMASK)?;
    locks::check_smrr(base, mask, tsegmb, bgsm)
        .map_err(|refusal| locked(refusal, format!("platform locks: {refusal}")))?;
    let (start, end) = locks::tseg(tsegmb, bgsm);
    Ok((
        (),
        Some(format!("SMRR covers TSEG, {start:#x} to {end:#x}")),
    ))
}

/// What hv reads of `table::LOCKS`' registers (`locks.rs`'s `read`), in the table's order, up to
/// the first lock that they leave open, which decides `check_closed`: `None` past it.
fn lock_values(record: &Record<'_>) -> Result<Vec<Option<u64>>, Fail> {
    let mut values = vec![None; LOCKS.len()];
    for (value, lock) in values.iter_mut().zip(&LOCKS) {
        *value = match lock.register {
            Register::Config(offset) => Some(config(record, offset)?.into()),
            Register::Msr(index) => lock_msr(record, index)?,
        };
        if !locks::closed(lock, *value) {
            break;
        }
    }
    Ok(values)
}

/// The host bridge's configuration doubleword at `offset`: hvloader records all 64.
fn config(record: &Record<'_>, offset: u8) -> Result<u32, Fail> {
    let value = record.reading(Tag::LOCKS, Reading::HOST_BRIDGE, offset.into());
    // A doubleword's reading holds 32 bits.
    value.map(|value| value as u32).ok_or_else(|| {
        Fail::Unknown(format!(
            "the record lacks the host bridge's doubleword at {offset:#x}"
        ))
    })
}

/// What hv's RDMSR of the bootstrap processor's lock MSR `index` gives, once hv's table knows the
/// host bridge: `None` where the MSR doesn't exist, which faults. hvloader reads only MSRs that
/// exist (docs/bare-metal.md): MSR_BIOS_DONE where the table knows the host bridge, unless CPUID
/// reports a hypervisor, and SMRR's where IA32_MTRRCAP reports it, unless the processor's model
/// keeps SMRR elsewhere. A reading that hv takes but hvloader didn't leaves the check unknown.
fn lock_msr(record: &Record<'_>, index: u32) -> Result<Option<u64>, Fail> {
    let exists = match index {
        MSR_BIOS_DONE => true,
        IA32_SMRR_PHYSBASE | IA32_SMRR_PHYSMASK => has_smrr(record)?,
        _ => {
            return Err(Fail::Unknown(format!(
                "the record has no rule for MSR {index:#x}"
            )));
        }
    };
    match record.reading(Tag::LOCKS, Reading::MSR, index) {
        _ if !exists => Ok(None),
        Some(value) => Ok(Some(value)),
        None => Err(Fail::Unknown(format!(
            "the record has no reading of MSR {index:#x}, which hv reads: hvloader doesn't sample \
             it under a hypervisor, or where SMRR is elsewhere"
        ))),
    }
}

/// Whether the processor has SMRR: IA32_MTRRCAP's bit 11, which hvloader reads where CPUID
/// reports MTRRs.
fn has_smrr(record: &Record<'_>) -> Result<bool, Fail> {
    match record.reading(Tag::LOCKS, Reading::MSR, mtrr::MTRRCAP) {
        Some(cap) => Ok(cap & (1 << 11) != 0),
        None if cpuid(record, 1, 0)?.edx & CPUID_MTRR == 0 => Ok(false),
        None => Err(Fail::Unknown(
            "the record lacks IA32_MTRRCAP, which CPUID reports".into(),
        )),
    }
}

/// The MTRRs' check (`root::ept`'s `read_mtrrs`): hv-partition's `variable_count` of the variable
/// ranges that IA32_MTRRCAP counts, in the record's MTRRs, where CPUID reports MTRRs.
fn variable_mtrrs(record: &Record<'_>) -> Result<((), Option<String>), Fail> {
    if cpuid(record, 1, 0)?.edx & CPUID_MTRR == 0 {
        return Ok(((), Some("no MTRRs".into())));
    }
    let cap = record.reading(Tag::MTRRS, Reading::MSR, mtrr::MTRRCAP);
    let cap = cap.ok_or_else(|| {
        Fail::Unknown("the record lacks IA32_MTRRCAP, which CPUID reports".into())
    })?;
    let count =
        variable_count(cap).map_err(|refusal| Fail::Refuse(Some(refusal.to_string()), None))?;
    Ok(((), Some(format!("{count} variable MTRRs"))))
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Verdict::Pass => "pass",
            Verdict::Refuse => "refuse",
            Verdict::Unknown => "unknown",
        })
    }
}

impl fmt::Display for Replay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for note in &self.notes {
            writeln!(f, "note: {note}")?;
        }
        for check in &self.checks {
            writeln!(f, "{}: {}", check.id, check.verdict)?;
            for line in [&check.message, &check.detail].into_iter().flatten() {
                writeln!(f, "  {line}")?;
            }
        }
        if let Some(census) = &self.census {
            let Census {
                frames,
                span,
                hv,
                root,
                reserved,
                bound,
                pool,
            } = census;
            writeln!(
                f,
                "census: {frames:#x} frames, {span:#x} of them with codes: {hv:#x} hv's, {root:#x} \
                 the root's, {reserved:#x} reserved"
            )?;
            writeln!(
                f,
                "identity domain: the frames below {bound:#x}; deposit pool: up to {:#x} frames, \
                 whose free list takes {} KiB of the boot pool",
                pool.capacity,
                pool.bytes.div_ceil(1024)
            )?;
        }
        Ok(())
    }
}
