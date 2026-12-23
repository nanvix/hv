//! hvloader: the UEFI application that loads hv and the root partition's payloads, and then hands
//! the machine over to hv. The boot protocol is in `hv_abi::boot`. For the bare-metal ladder, it
//! also follows a one-shot choice of the boot, starts the root's kernel without hv in native mode,
//! and, with `[ladder]` in `\EFI\hv\hv.toml`, makes each boot's directory in `HVRESULTS`, boots
//! its default stage, and powers the machine off rather than return to the firmware
//! (docs/bare-metal.md, "Unattended runs").

#![no_std]
#![no_main]

extern crate alloc;

mod console;
mod error;
mod handoff;
mod memory;
mod native;
mod pci;
mod persist;
mod platform;
mod record;
mod results;
mod tco;
mod volume;

use alloc::vec;
use core::convert::Infallible;
use core::str;

use hv_abi::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Console, HvMemory, MemoryMap, PAGE_SIZE,
    PhysRange, RootPayloads, Settings, UnsafeSettings,
};
use hv_bm_format::prevlog::{self, Prevlog};
use hvloader_core::config::{self, Config, Stage};
use hvloader_core::elf::Image;
use hvloader_core::oneshot::{self, Choice};
use uefi::runtime::{self, ResetType};
use uefi::{Status, entry};

use crate::console::println;
use crate::error::{Error, Result};
use crate::memory::{Allocation, Handover, Pages};
use crate::results::Results;
use crate::tco::Watchdog;
use crate::volume::Volume;

/// hvloader's configuration, on the boot volume, unless the one-shot names a variant's. Only this
/// one's `[ladder]` counts.
const CONFIG_PATH: &str = r"\EFI\hv\hv.toml";

/// The highest address that the AP startup pages may include: below the top 1 KiB of the 640 KiB
/// of base memory, which Linux reads when it looks for an MP table, and which the root can't read
/// if hv keeps it.
const TRAMPOLINE_LIMIT: u64 = 0x9_efff;

/// The highest address that hv's reserve should include. A VT-d unit ignores address bits at or
/// above its host address width (HAW, from the DMAR), and hv's VT-d queues and status words come
/// from the reserve, so it goes below 2^39, the narrowest HAW of real hardware.
const RESERVE_LIMIT: u64 = (1u64 << 39) - 1;

/// The highest address that hv's reserve includes where it fits: hv takes the hv-ctl device's ECAM
/// range from the reserve, and Linux may ignore an MCFG range above 4 GiB, and with it every other
/// one (docs/architecture/hv-ctl.md).
const LOW_RESERVE_LIMIT: u64 = (1u64 << 32) - 1;

#[entry]
fn main() -> Status {
    let Err(error) = run();
    println!("hvloader: {error}");
    Status::LOAD_ERROR
}

fn run() -> Result<Infallible> {
    // First: every later allocation could take, and zero, the previous boot's log. The region
    // stays claimed through every boot that hvloader tries, until it hands it over to hv.
    let mut log_region = persist::claim();
    let persistent_log = log_region
        .as_ref()
        .map_or_else(PhysRange::default, Allocation::range);
    let (oneshot, (config, unattended)) = {
        let mut volume = Volume::open()?;
        let oneshot = take_oneshot(&mut volume);
        (oneshot, read_config(&mut volume, CONFIG_PATH))
    };
    // A stick with `[ladder]` never returns to the firmware, even if its configuration is invalid.
    let config = match config {
        Err(error) if unattended => {
            power_off(&error, r"\EFI\hv\hv.toml has [ladder], but no boot", None)
        }
        config => config,
    };
    let ladder = config.as_ref().ok().and_then(|config| config.ladder);
    let default = ladder.map_or(Stage::Hv, |ladder| ladder.default);
    let mut results = None;
    if let Some(ladder) = ladder {
        let name = match default {
            Stage::Native => "native",
            Stage::Hv => "hv",
        };
        println!("hvloader: the ladder's default stage is {name}");
        let watchdog = Watchdog::find(ladder.watchdog_seconds);
        // Without its directory, a boot would leave no record, and a loop of boots that the
        // runner never sees, such as native Linux hanging into the watchdog, would never end.
        let mut opened = Results::open(ladder.max_boots, watchdog).unwrap_or_else(|error| {
            power_off(&error, "hvloader can't make the boot's directory", None)
        });
        let seq = hvloader_core::results::name(opened.seq);
        println!(r"hvloader: this boot's directory is HVRESULTS\boot\{seq}");
        if let Some(region) = &log_region {
            write_prevlog(region, &mut opened);
        }
        results = Some(opened);
    }
    // After the region's copy to the boot's record, if there's one. The copy is best-effort, and
    // the region is cleared even without it: the one-shot asks hv to start the region over at its
    // boot 0, as the variant of a `panic-then-replay` step needs.
    if let Some(Choice::Hv { fresh: true, .. }) = &oneshot
        && let Some(region) = &mut log_region
    {
        persist::clear(region);
    }
    // A one-shot `native` with a native default gets one try, as the default.
    if let Some(choice) = oneshot
        && !(choice == Choice::Native && default == Stage::Native)
    {
        let Err(error) = boot_oneshot(choice, &config, persistent_log, results.as_mut());
        // Returning to the firmware could boot the machine's own OS, and stall the ladder.
        println!("hvloader: {error}");
        println!(
            "hvloader: the one-shot's boot failed before hand-over, so hvloader boots the default"
        );
    }
    let Err(error) =
        config.and_then(|config| boot(default, &config, persistent_log, results.as_mut()));
    if ladder.is_none() {
        return Err(error);
    }
    power_off(
        &error,
        "the default boot failed before hand-over",
        results.as_mut(),
    )
}

/// Logs why, keeps the log in the boot's directory, if there's one, and powers the machine off:
/// only a stick that someone watches returns to the firmware, which could boot the machine's own
/// OS, and stall the ladder.
pub(crate) fn power_off(error: &Error, why: &str, results: Option<&mut Results>) -> ! {
    println!("hvloader: {error}");
    println!("hvloader: {why}, so hvloader powers the machine off");
    if let Some(results) = results {
        results.write_log();
    }
    runtime::reset(ResetType::SHUTDOWN, Status::LOAD_ERROR, None)
}

/// Writes the persistent log region, as hvloader found it, to `prevlog.bin` in the boot's
/// directory, if its header checks out as hv checks it: the log of the last boot of hv, which a
/// reset may have ended (docs/bare-metal.md). The copy has zeros for the ring's bytes that no boot
/// of hv wrote. A copy that hvloader can't write is lost; the boot goes on.
fn write_prevlog(region: &Allocation, results: &mut Results) {
    let mut copy = vec![0; prevlog::SIZE];
    let Some(log) = prevlog::copy(region.bytes(), &mut copy)
        .then(|| Prevlog::parse(&copy))
        .flatten()
    else {
        println!("hvloader: the persistent log region holds no log of hv's, so no prevlog.bin");
        return;
    };
    println!(
        "hvloader: prevlog.bin: the region's boot {}, with {} bytes of log",
        log.boot, log.written
    );
    if let Err(error) = results.write("prevlog.bin", &copy) {
        println!("hvloader: {error}");
    }
}

/// Reads and deletes the one-shot, if there is one. hvloader follows it only once it's gone from
/// the disk, so that a boot that fails doesn't come back to the same choice.
fn take_oneshot(volume: &mut Volume) -> Option<Choice> {
    let contents = volume
        .take(oneshot::PATH, oneshot::MAX_LEN + 1)
        .inspect_err(|error| println!("hvloader: {error}; hvloader ignores the one-shot"))
        .ok()??;
    let choice = Choice::parse(&contents);
    match &choice {
        Some(Choice::Native) => println!("hvloader: the one-shot chooses native"),
        Some(Choice::Hv { variant, fresh }) => {
            let fresh = if *fresh { " fresh" } else { "" };
            println!("hvloader: the one-shot chooses hv {variant}{fresh}");
        }
        None => println!(
            "hvloader: the one-shot is neither `native` nor `hv <variant>`; hvloader ignores it"
        ),
    }
    choice
}

/// Boots the one-shot's `choice`: hv with the variant's configuration, or the root's kernel
/// without hv, as `\EFI\hv\hv.toml`, `config`, says.
fn boot_oneshot(
    choice: Choice,
    config: &Result<Config>,
    persistent_log: PhysRange,
    results: Option<&mut Results>,
) -> Result<Infallible> {
    match choice {
        Choice::Hv { variant, .. } => {
            let mut volume = Volume::open()?;
            let config = read_config(&mut volume, &oneshot::config(&variant)).0?;
            boot_hv(volume, &config, persistent_log, results)
        }
        Choice::Native => {
            let config = config.as_ref().map_err(Error::new)?;
            boot(Stage::Native, config, persistent_log, results)
        }
    }
}

/// Boots `stage` as `config` says, with the persistent log region that `run` claimed, which
/// native mode keeps from the root's kernel and hv gets, and the boot's directory in `HVRESULTS`,
/// if there's one, where hvloader keeps its log right before it hands the machine over.
fn boot(
    stage: Stage,
    config: &Config,
    persistent_log: PhysRange,
    results: Option<&mut Results>,
) -> Result<Infallible> {
    let mut volume = Volume::open()?;
    match stage {
        Stage::Native => native::boot(&mut volume, &config.root, persistent_log, results),
        Stage::Hv => boot_hv(volume, config, persistent_log, results),
    }
}

/// Boots hv as `config` says.
fn boot_hv(
    mut volume: Volume,
    config: &Config,
    persistent_log: PhysRange,
    mut results: Option<&mut Results>,
) -> Result<Infallible> {
    // What hvloader allocates for hv; returning to the firmware frees it.
    let mut handover = Handover::default();
    let seq = results.as_ref().map(|results| results.seq);
    let mut file = volume.read(&config.hv.image)?;
    let image = Image::parse(file.bytes())
        .map_err(|error| Error::new(format_args!("{}: {error}", config.hv.image)))?;
    let mut memory = Pages::allocate(image.size())?;
    image.load(memory.as_mut_slice());
    let framebuffer = platform::framebuffer();
    let memory_end = platform::memory_end()?.max(framebuffer.memory.base + framebuffer.memory.size);
    let entry = handoff::entry_state(&image, memory.base(), memory_end, &mut handover)?;
    let entry_point = image.entry();
    let image = PhysRange {
        base: handover.add(memory).base,
        size: image.size(),
    };
    drop(file);
    println!(
        "hvloader: {}: {:#x}, entry {entry_point:#x}",
        config.hv.image, image.base
    );
    let root = RootPayloads {
        kernel: load(&mut volume, &mut handover, &config.root.kernel)?,
        initrd: match &config.root.initrd {
            Some(path) => load(&mut volume, &mut handover, path)?,
            None => PhysRange::default(),
        },
        cmdline: cmdline(
            &mut handover,
            &hvloader_core::results::cmdline(&config.root.cmdline, seq),
        )?,
    };
    drop(volume);
    let reserve = config.hv.reserve();
    // The reserve goes below 4 GiB if it fits, for the hv-ctl device's ECAM range, which hv
    // presents only there. The firmware fills a range from its top, so the reserve would otherwise
    // land above 4 GiB on any machine with memory there. Failing that, it goes below the VT-d limit.
    // If the firmware can't place it there either, whatever its reason, the reserve goes anywhere:
    // hv then refuses a VT-d unit whose width can't reach it, rather than this loader refusing the
    // machine. If the firmware can't place it at all, that error stops the boot.
    let pool = Pages::allocate_below(reserve, Some(LOW_RESERVE_LIMIT))
        .or_else(|_| Pages::allocate_below(reserve, Some(RESERVE_LIMIT)))
        .or_else(|error| {
            println!(
                "hvloader: can't place hv's reserve below {} GiB ({error}); it goes anywhere",
                (RESERVE_LIMIT + 1) >> 30
            );
            Pages::allocate(reserve)
        })?;
    // The AP trampoline, then the PML4 that the APs start on (`HvMemory::ap_trampoline`).
    let trampoline = Pages::allocate_below(2 * PAGE_SIZE, Some(TRAMPOLINE_LIMIT))?;
    let hv = HvMemory {
        image,
        pool: handover.add(pool),
        ap_trampoline: handover.add(trampoline),
        deposit_limit: config.hv.deposit_mib.map_or(0, |mib| u64::from(mib) << 20),
        partitions: config.hv.partitions,
        reserved: 0,
        persistent_log,
    };
    println!(
        "hvloader: reserved {} KiB at {:#x} ({} partitions), AP trampoline at {:#x}, cmdline at {:#x}",
        reserve >> 10,
        hv.pool.base,
        config.hv.partitions,
        hv.ap_trampoline.base,
        root.cmdline.base
    );
    let info = BootInfo {
        magic: BOOT_INFO_MAGIC,
        version: BOOT_INFO_VERSION,
        size: size_of::<BootInfo>() as u32,
        console: Console {
            serial_port: config.hv.serial_port,
            panic_seconds: config.hv.panic_seconds,
            log_level: config.hv.log_level,
        },
        memory_map: MemoryMap::default(),
        firmware: platform::firmware_tables(),
        framebuffer,
        hv,
        entry,
        root,
        unsafe_settings: UnsafeSettings {
            flags: if config.hv.unsafe_vtd_without_catch_all {
                UnsafeSettings::VTD_WITHOUT_CATCH_ALL
            } else {
                0
            } | if config.hv.unsafe_unlocked_platform {
                UnsafeSettings::UNLOCKED_PLATFORM
            } else {
                0
            } | if config.hv.unsafe_missing_microcode {
                UnsafeSettings::MISSING_MICROCODE
            } else {
                0
            },
            reserved: 0,
        },
        settings: Settings {
            flags: if config.hv.smt { Settings::SMT } else { 0 },
            reserved: 0,
        },
    };
    println!("hvloader: starting hv");
    if let Some(results) = results.as_deref_mut() {
        results.write_log();
    }
    handoff::enter(info, entry_point, handover, results)
}

/// Reads the configuration at `path`, and whether it has a `[ladder]` table, valid or not.
fn read_config(volume: &mut Volume, path: &str) -> (Result<Config>, bool) {
    println!("hvloader: configuration {path}");
    let mut file = match volume.read(path) {
        Ok(file) => file,
        Err(error) => return (Err(error), false),
    };
    let bytes = file.bytes();
    let config = str::from_utf8(bytes)
        .map_err(|_| Error::new(format_args!("{path}: not UTF-8")))
        .and_then(|text| {
            config::parse(text).map_err(|error| Error::new(format_args!("{path}: {error}")))
        });
    (config, config::has_ladder(bytes))
}

/// Reads one of the root's payloads, for hv.
fn load(volume: &mut Volume, handover: &mut Handover, path: &str) -> Result<PhysRange> {
    let payload = volume.read(path)?.hand_over(handover);
    println!(
        "hvloader: {path}: {:#x}, {} bytes",
        payload.base, payload.size
    );
    Ok(payload)
}

/// Copies the root's command line into pages of its own, followed by a NUL.
fn cmdline(handover: &mut Handover, cmdline: &str) -> Result<PhysRange> {
    let mut pages = Pages::allocate(cmdline.len() as u64 + 1)?;
    pages.as_mut_slice()[..cmdline.len()].copy_from_slice(cmdline.as_bytes());
    Ok(PhysRange {
        base: handover.add(pages).base,
        size: cmdline.len() as u64,
    })
}
