//! The scenario format (tests/scenarios/README.md).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path};

use anyhow::{Context, Result, bail, ensure};
use hv_bm::state::{End, Outcome};
use serde::Deserialize;

use crate::image::MAX_RESULTS_GIB;

/// How to boot a scenario, and what passing means.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Scenario {
    /// Whether the guest needs VT-x, which only WHPX provides.
    #[serde(default)]
    pub vmx: bool,
    /// Whether the guest needs AMD-V (SVM) with nested paging, which TCG emulates, and WHPX exposes
    /// on an AMD host.
    #[serde(default)]
    pub svm: bool,
    /// QEMU's IOMMU: Intel's by default, whose DMAR hv's VT-d takes, or AMD's, whose IVRS hv's
    /// AMD-Vi takes (docs/architecture/boot.md, "AMD-Vi first").
    #[serde(default)]
    pub iommu: Iommu,
    /// Whether the scenario needs UEFI variables that persist from one of its boots to the next,
    /// such as the persistent log region's address, by which a later boot finds the previous
    /// boot's log. KVM runs keep OVMF's variables read-only, so they refuse it. Single boots don't
    /// need it: hvloader's one-shot is a file on the ESP.
    #[serde(default)]
    pub persistent_variables: bool,
    /// QEMU CPU flags that a KVM run adds to `-cpu host`, such as `-spec-ctrl`, so that hv runs
    /// on a CPU without what they hide, or with what they set. Only KVM runs take them, so the
    /// other accelerators refuse the scenario rather than run hv on another CPU.
    #[serde(default)]
    pub kvm_cpu_flags: Vec<String>,
    /// Whether only KVM runs take the scenario, for what the other accelerators don't do.
    #[serde(default)]
    pub kvm_only: bool,
    pub timeout_secs: u64,
    /// The timeout of a KVM run, if it's longer than `timeout_secs`: under KVM's nesting, each of a
    /// child's exits that goes to the root costs a few milliseconds (docs/ci.md, "The KVM lane").
    pub kvm_timeout_secs: Option<u64>,
    /// The value that the guest writes to isa-debug-exit when it passes, unless it passes by
    /// shutting down (`shutdown`).
    debug_exit: Option<u8>,
    /// Whether the guest passes by ending QEMU itself, with a power-off or, under `-no-reboot`, a
    /// reset, instead of writing isa-debug-exit. The serial markers tell the two apart.
    #[serde(default)]
    shutdown: bool,
    pub smp: Option<u32>,
    pub memory_mib: Option<u32>,
    /// Cargo features to build hv with, such as a test hook.
    #[serde(default)]
    pub hv_features: Vec<String>,
    #[serde(default)]
    pub qemu_args: Vec<String>,
    #[serde(default)]
    pub esp: Esp,
    /// A bare-metal package that QEMU boots directly, instead of firmware and an ESP.
    pub kernel: Option<Kernel>,
    /// The root partition's disk, whose kernel hv boots from the ESP.
    pub root: Option<Root>,
    /// A disk that a tool makes outside the repository, such as the Windows Server child's image
    /// (docs/windows-images.md), which QEMU attaches to the root too. Without it, xtask skips the
    /// scenario.
    pub local_disk: Option<LocalDisk>,
    /// Boots one disk laid out as the bare-metal USB image, instead of an ESP disk and the root
    /// disk.
    pub usb: Option<Usb>,
    #[serde(default)]
    pub serial: Serial,
    /// A check of the display, once COM1 holds a marker.
    pub screen: Option<Screen>,
    /// A command for QEMU's monitor, once a serial log holds a marker.
    pub monitor: Option<MonitorCommand>,
    /// What the ladder's run (`[usb] ladder`) must have recorded by the stick's power-off.
    pub ladder: Option<Ladder>,
}

/// The IOMMU that QEMU's q35 gets, which comes before the other PCI devices.
#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Iommu {
    /// `intel-iommu`, whose DMAR lists its units.
    #[default]
    Intel,
    /// `amd-iommu`, whose IVRS lists its IOMMU.
    Amd,
}

/// What the ladder's run must have recorded on HVRESULTS (docs/bare-metal.md, "Unattended runs"):
/// how it ended, and the results of steps, by their names.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ladder {
    pub end: End,
    #[serde(default)]
    pub steps: BTreeMap<String, Outcome>,
}

/// A check of the display: once `hv.log` holds `after`, xtask has QEMU dump the screen, and the
/// share `at_least` of its pixels or more must be exactly `color`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Screen {
    pub after: String,
    /// A 24-bit RGB value.
    pub color: u32,
    pub at_least: f64,
}

/// Something that happens to the machine during the run: a second after `hv.log` or `root.log` holds
/// `after`, xtask gives QEMU's monitor `command`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MonitorCommand {
    pub after: String,
    pub command: String,
}

/// The text that each serial log must contain, in order, for the scenario to pass.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Serial {
    #[serde(default)]
    pub com1: Vec<String>,
    #[serde(default)]
    pub com2: Vec<String>,
    /// Markers of `com1`'s or `com2`'s that runs under KVM don't check, for what KVM's nesting
    /// can't show, each spelled as there.
    #[serde(default, rename = "kvm-skip")]
    pub kvm_skip: Vec<String>,
}

impl Serial {
    /// The markers that a run checks, under KVM if `kvm`: those of `com1` and `com2` that aren't
    /// in `kvm-skip` there, else all of them.
    pub fn for_run(&self, kvm: bool) -> Serial {
        let kept = |markers: &[String]| {
            (markers.iter())
                .filter(|marker| !kvm || !self.kvm_skip.contains(marker))
                .cloned()
                .collect()
        };
        Serial {
            com1: kept(&self.com1),
            com2: kept(&self.com2),
            kvm_skip: Vec::new(),
        }
    }
}

/// The ESP's contents besides hv.
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Esp {
    /// The bare-metal package that boots as `\EFI\BOOT\BOOTX64.EFI` (default: hvloader).
    pub boot: Option<String>,
    /// More files: each ESP path, with its source path relative to the repository root.
    #[serde(default)]
    pub files: BTreeMap<String, String>,
    /// Files for runs under KVM, which take them instead of `files`' at the same ESP paths, spelled
    /// as there, and so each path must be one of `files`': each ESP path, with its source path
    /// relative to the repository root. A root command line can so say what hv does under KVM's
    /// nesting, which forces no MWAIT or MONITOR exit.
    #[serde(default, rename = "kvm-files")]
    pub kvm_files: BTreeMap<String, String>,
    /// Linux boot-protocol kernels: each ESP path, with the bare-metal package whose flat image
    /// goes there as a bzImage.
    #[serde(default)]
    pub kernels: BTreeMap<String, String>,
    /// Flat test payloads, for the partitions that a driver in the root runs: each ESP path, with
    /// the bare-metal package whose flat image goes there.
    #[serde(default)]
    pub payloads: BTreeMap<String, String>,
    /// UEFI applications: each ESP path, with the bare-metal package whose image goes there as it
    /// is, such as a stand-in for a Linux kernel's EFI stub.
    #[serde(default)]
    pub apps: BTreeMap<String, String>,
    /// The files that HVRESULTS must hold after the run, by their paths in it. With the key, the
    /// ESP's disk has an HVRESULTS volume after the ESP, and xtask copies its files out.
    pub results: Option<Vec<String>>,
    /// The `bootinfo.bin` files among `results` that native boots wrote, which hold the memory map
    /// alone. Every other `bootinfo.bin` there must be a boot of hv's, with BootInfo and the
    /// command line.
    #[serde(rename = "native-records")]
    pub native_records: Option<Vec<String>>,
}

impl Esp {
    /// The ESP's files for a run, under KVM if `kvm`: `files`, with `kvm-files` in place of those
    /// at the same ESP paths.
    pub fn files_for(&self, kvm: bool) -> BTreeMap<String, String> {
        let mut files = self.files.clone();
        if kvm {
            files.extend(self.kvm_files.clone());
        }
        files
    }
}

/// What QEMU's `-kernel` boots under its own firmware (SeaBIOS): a bare-metal package's ELF, or a
/// crate's of its own, through its PVH note, or a Linux kernel image, through the Linux boot
/// protocol.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Kernel {
    /// The bare-metal package.
    pub package: Option<String>,
    /// A kernel image, relative to the repository root, such as the minimal child's
    /// `target/images/minimal/vmlinuz` from `cargo xtask images`.
    pub image: Option<String>,
    /// A bare-metal crate that is a workspace of its own, such as a probe under tests/probes, by its
    /// manifest relative to the repository root: xtask builds it for `x86_64-unknown-none`.
    pub manifest: Option<String>,
    /// The command line, which QEMU passes in the PVH start info or the Linux boot parameters.
    pub cmdline: Option<String>,
    /// A bare-metal package whose flat image QEMU passes as the initrd, the PVH start info's
    /// first module.
    pub initrd: Option<String>,
    /// An initrd, relative to the repository root, such as the minimal child's
    /// `target/images/minimal/initramfs.img`.
    pub initrd_image: Option<String>,
}

/// A root disk, as `cargo xtask images` builds it: QEMU attaches it, and hv boots its kernel and
/// initramfs, which the image build copied out of it, with its command line.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Root {
    /// The disk image, relative to the repository root.
    pub disk: String,
    /// The directory with the disk's `vmlinuz`, `initramfs.img`, and `cmdline`, relative to the
    /// repository root.
    pub boot: String,
    /// Arguments that follow the disk's command line.
    pub cmdline: Option<String>,
    /// The partition cap that hv.toml sets, the root's included: hv's default without it.
    pub partitions: Option<u32>,
    /// Whether hv.toml turns SMT on (`smt`), so that every hardware thread runs a root vCPU.
    #[serde(default)]
    pub smt: bool,
}

/// A disk image that a tool makes outside the repository, in the local images' directory
/// (`$HV_IMAGES_DIR`, else `%LOCALAPPDATA%\hv\images`). QEMU attaches it as an NVMe disk with
/// `snapshot=on`, so the run's writes are discarded, and the image stays as the tool made it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct LocalDisk {
    /// The image's path in the local images' directory, such as `windows-server-2025/windows.vhd`.
    pub image: String,
    pub format: DiskFormat,
    /// The NVMe disk's serial number, by which the root finds it, as
    /// `/dev/disk/by-id/nvme-QEMU_NVMe_Ctrl_<serial>`.
    pub serial: String,
    /// What makes the image, which the message that skips the scenario without it names.
    pub made_by: String,
}

/// A disk image's format, as QEMU names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DiskFormat {
    Raw,
    /// A VHD, such as the fixed one that OpenVMM creates.
    Vpc,
}

impl DiskFormat {
    /// QEMU's name for the format.
    pub fn name(self) -> &'static str {
        match self {
            Self::Raw => "raw",
            Self::Vpc => "vpc",
        }
    }
}

/// The bare-metal USB image's layout (`cargo xtask image usb`): the `[root]` disk with the
/// scenario's ESP in place of its own, then the HVCHILD and HVRESULTS partitions, as one disk.
#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Usb {
    /// The bus that QEMU attaches the disk to.
    #[serde(default)]
    pub bus: Bus,
    /// The disk image that HVCHILD holds, relative to the repository root, such as
    /// `target/images/child.raw`. Without it, the disk has no HVCHILD.
    pub child: Option<String>,
    /// The size of HVRESULTS, in MiB.
    #[serde(default = "Usb::default_results_mib")]
    pub results_mib: u64,
    /// The plan.toml that makes the disk the unattended ladder's stick, as `cargo xtask image usb
    /// --ladder` builds it, relative to the repository root: the stick's own ESP, in place of the
    /// scenario's, and a run that reboots through the plan's steps until the stick powers itself
    /// off.
    pub ladder: Option<String>,
}

impl Usb {
    /// HVRESULTS's size by default: the smallest, which holds a scenario's few files.
    fn default_results_mib() -> u64 {
        64
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Bus {
    /// A USB stick, on an xHCI controller.
    #[default]
    Usb,
    Nvme,
}

/// How a run that passes ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    /// The guest writes this value to isa-debug-exit.
    DebugExit(u8),
    /// QEMU exits by itself with status 0: the guest powered off, or reset under `-no-reboot`.
    Shutdown,
}

impl Scenario {
    pub fn load(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        Self::parse(&text).with_context(|| format!("failed to parse {}", path.display()))
    }

    /// Makes a ladder's scenario build its stick from the plan.toml at `plan`, such as an
    /// iteration's, in place of its own. Its run then passes once the stick powers itself off, with
    /// its bundle whole: `[ladder]` and the serial markers are the scenario's own plan's, so they're
    /// left out, but for the power-off's.
    pub fn with_plan(&mut self, plan: &Path) -> Result<()> {
        let usb = (self.usb.as_mut())
            .filter(|usb| usb.ladder.is_some())
            .context("--plan is for a ladder's scenario, one with [usb] ladder")?;
        let plan = std::path::absolute(plan)
            .with_context(|| format!("failed to find {}", plan.display()))?;
        // `[usb] ladder` is a TOML string, so the path must be UTF-8 as it is.
        let plan = (plan.to_str()).with_context(|| format!("{} isn't UTF-8", plan.display()))?;
        usb.ladder = Some(plan.to_owned());
        self.ladder = None;
        self.serial = Serial {
            com1: Vec::new(),
            com2: vec!["reboot: Power down".to_owned()],
            kvm_skip: Vec::new(),
        };
        Ok(())
    }

    /// How a run of the scenario that passes ends.
    pub fn exit(&self) -> Exit {
        match self.debug_exit {
            Some(value) => Exit::DebugExit(value),
            None => Exit::Shutdown,
        }
    }

    /// Parses and checks a scenario, with its hv features sorted and deduplicated, so that equal
    /// sets build hv the same way.
    fn parse(text: &str) -> Result<Self> {
        let mut scenario: Self = toml::from_str(text)?;
        match (scenario.debug_exit, scenario.shutdown) {
            // QEMU's own errors exit with 1, as debug-exit 0 would, and POSIX keeps 8 bits of
            // status.
            (Some(value), false) => ensure!(
                (1..0x80).contains(&value),
                "debug-exit must be in 0x01..=0x7f"
            ),
            // A guest that dies early ends QEMU with status 0 too: only its markers show that the
            // run got where it should, under KVM too. An empty marker is in every log, so it shows
            // nothing.
            (None, true) => {
                let kvm = scenario.serial.for_run(true);
                ensure!(
                    (kvm.com1.iter().chain(&kvm.com2)).any(|marker| !marker.is_empty()),
                    "a shutdown scenario needs serial markers, one of them not empty and not in \
                     kvm-skip: they tell its power-off or reset from a guest that died"
                )
            }
            (Some(_), true) => bail!("a scenario passes through debug-exit or shutdown, not both"),
            (None, false) => bail!("a scenario needs debug-exit, or shutdown = true"),
        }
        let esp = &scenario.esp;
        ensure!(
            !(scenario.vmx && scenario.svm),
            "a scenario needs VT-x or SVM, not both"
        );
        // Each flag is one of `-cpu`'s comma-separated properties.
        if let Some(flag) = (scenario.kvm_cpu_flags.iter())
            .find(|flag| flag.is_empty() || flag.contains(|c: char| c == ',' || c.is_whitespace()))
        {
            bail!("kvm-cpu-flags: {flag:?} isn't one QEMU CPU flag");
        }
        if let Some(kvm) = scenario.kvm_timeout_secs {
            ensure!(
                kvm > scenario.timeout_secs,
                "kvm-timeout-secs must be longer than timeout-secs"
            );
        }
        let serial = &scenario.serial;
        if let Some(marker) = (serial.kvm_skip.iter())
            .find(|marker| !serial.com1.contains(marker) && !serial.com2.contains(marker))
        {
            bail!("[serial] kvm-skip: {marker:?} isn't a marker of com1's or com2's");
        }
        if let Some(kernel) = &scenario.kernel {
            let boots = [&kernel.package, &kernel.image, &kernel.manifest];
            ensure!(
                boots.iter().filter(|boot| boot.is_some()).count() == 1,
                "[kernel] boots a bare-metal package, a kernel image, or a crate of its own: it \
                 needs one of package, image, and manifest"
            );
            ensure!(
                kernel.initrd.is_none() || kernel.initrd_image.is_none(),
                "[kernel] passes one initrd: initrd (a package) or initrd-image, not both"
            );
            // Such a scenario builds no bare-metal package, so it builds no hv either.
            ensure!(
                kernel.package.is_some()
                    || kernel.initrd.is_some()
                    || scenario.hv_features.is_empty(),
                "hv-features: a [kernel] scenario that names no package builds no hv"
            );
        }
        ensure!(
            scenario.kernel.is_none()
                || (esp.boot.is_none()
                    && esp.files.is_empty()
                    && esp.kvm_files.is_empty()
                    && esp.kernels.is_empty()
                    && esp.payloads.is_empty()
                    && esp.apps.is_empty()
                    && esp.results.is_none()),
            "a [kernel] scenario boots without an ESP"
        );
        if let Some(path) = (esp.kvm_files.keys()).find(|path| !esp.files.contains_key(*path)) {
            bail!("[esp.kvm-files] replaces [esp.files]' files, which have no {path}");
        }
        ensure!(
            scenario.kernel.is_none() || scenario.root.is_none(),
            "a [kernel] scenario boots without a root disk"
        );
        ensure!(
            (esp.native_records.iter().flatten()).all(|record| {
                Path::new(record).file_name() == Some("bootinfo.bin".as_ref())
                    && esp.results.iter().flatten().any(|f| f == record)
            }),
            "[esp] native-records names only bootinfo.bin files that [esp] results lists"
        );
        ensure!(
            scenario.usb.is_none() || scenario.root.is_some(),
            "a [usb] scenario needs a [root] disk, which the USB disk is made from"
        );
        if let Some(partitions) = scenario.root.as_ref().and_then(|root| root.partitions) {
            ensure!(
                (1..=hv_abi::boot::MAX_PARTITIONS).contains(&partitions),
                "[root] partitions: {partitions} isn't from 1 to {}",
                hv_abi::boot::MAX_PARTITIONS
            );
        }
        if let Some(disk) = &scenario.local_disk {
            ensure!(
                scenario.root.is_some() && scenario.usb.is_none(),
                "[local-disk] goes to the root, beside its disk: it needs [root], and no [usb]"
            );
            let parts = Path::new(&disk.image).components();
            ensure!(
                !disk.image.is_empty()
                    && parts
                        .into_iter()
                        .all(|part| matches!(part, Component::Normal(_))),
                "[local-disk] image: {:?} isn't a relative path inside the local images' directory, \
                 such as \"windows-server-2025/windows.vhd\"",
                disk.image
            );
            // NVMe's serial numbers have 20 bytes, and xtask's own disks have theirs.
            ensure!(
                (1..=20).contains(&disk.serial.len())
                    && disk.serial.bytes().all(|byte| byte.is_ascii_alphanumeric())
                    && !["hvesp", "hvroot", "hvusb"].contains(&disk.serial.as_str()),
                "[local-disk] serial: {:?} isn't 1 to 20 letters and digits, other than hvesp, \
                 hvroot, and hvusb",
                disk.serial
            );
            ensure!(
                !disk.made_by.is_empty(),
                "[local-disk] made-by can't be empty"
            );
        }
        if let Some(usb) = (scenario.usb.as_ref()).filter(|usb| usb.ladder.is_some()) {
            ensure!(
                scenario.shutdown,
                "a ladder's run passes once the stick powers itself off: it needs shutdown = true"
            );
            // The stick's command line keeps NVMe disks down, and it's the stick's own.
            ensure!(
                usb.bus == Bus::Usb,
                "a ladder's stick boots from USB, since its command line keeps NVMe disks down"
            );
            // hv-bm-probe predicts the CPUs' roles with SMT off. Before a stick may take `smt`, the
            // probe has to predict them from the stick's setting, through hv-smp's `smt_on` and
            // `runs_root_smt`.
            ensure!(
                (scenario.root.as_ref()).is_none_or(|root| {
                    root.cmdline.is_none() && root.partitions.is_none() && !root.smt
                }),
                "a ladder's stick boots with its own command line and hv.toml: its [root] takes \
                 no cmdline, partitions, or smt"
            );
            ensure!(
                scenario.hv_features.is_empty()
                    && esp.boot.is_none()
                    && esp.files.is_empty()
                    && esp.kvm_files.is_empty()
                    && esp.kernels.is_empty()
                    && esp.payloads.is_empty()
                    && esp.apps.is_empty()
                    && esp.results.is_none(),
                "a ladder's stick has its own ESP, from its plan: it takes no [esp] or hv-features"
            );
            ensure!(
                scenario.screen.is_none() && scenario.monitor.is_none(),
                "a ladder's run boots several times, so it takes no [screen] or [monitor]"
            );
        } else {
            ensure!(
                scenario.ladder.is_none(),
                "[ladder] checks a ladder's run: it needs [usb] ladder"
            );
        }
        // As `cargo xtask image usb --results-gib` allows: 64 MiB to 64 GiB.
        ensure!(
            (scenario.usb.as_ref())
                .is_none_or(|usb| (64..=MAX_RESULTS_GIB << 10).contains(&usb.results_mib)),
            "[usb] results-mib is HVRESULTS's size in MiB, from 64 to 65536"
        );
        for file in scenario.esp.results.iter().flatten() {
            let parts = Path::new(file).components();
            ensure!(
                !file.is_empty()
                    && parts
                        .into_iter()
                        .all(|part| matches!(part, Component::Normal(_))),
                "[esp] results: {file:?} isn't a relative path inside HVRESULTS, such as \
                 \"boot/0000/hvloader.log\""
            );
        }
        for feature in &scenario.hv_features {
            ensure!(
                !feature.is_empty()
                    && feature
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_'),
                "hv-features: {feature:?} isn't the name of one of hv's cargo features"
            );
        }
        if let Some(screen) = &scenario.screen {
            ensure!(!screen.after.is_empty(), "[screen] after can't be empty");
            ensure!(
                screen.color <= 0xff_ffff,
                "[screen] color is a 24-bit RGB value"
            );
            ensure!(
                screen.at_least > 0.0 && screen.at_least <= 1.0,
                "[screen] at-least is a share of the pixels, above 0 and at most 1"
            );
        }
        if let Some(monitor) = &scenario.monitor {
            ensure!(!monitor.after.is_empty(), "[monitor] after can't be empty");
            // The monitor ends a command at either character.
            ensure!(
                !monitor.command.is_empty() && !monitor.command.contains(['\n', '\r']),
                "[monitor] command is one line"
            );
            ensure!(
                scenario.screen.is_none(),
                "QEMU's monitor takes one command in a run, for [screen] or [monitor]"
            );
        }
        scenario.hv_features.sort();
        scenario.hv_features.dedup();
        Ok(scenario)
    }
}

#[cfg(test)]
mod tests;
