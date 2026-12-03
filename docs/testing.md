# Testing

How hv is tested: the test layers, the QEMU scenarios, fixtures, and fuzzing. It follows PLAN.md §8. The
architecture of the build and test system (the nesting levels, the scenario framework, and CI) is on the
[build and test](architecture/build-and-test.md) page.

## Test layers

| Layer | What it covers | Where it runs |
|---|---|---|
| Verification | Every verified crate passes Verus within its rlimit budget, and the trusted base doesn't grow without review | CI, every PR; locally with `cargo xtask verify` |
| Unit and property tests | The pure-logic crates, on the host | CI, every PR; locally with `cargo xtask test` |
| Fuzzing | ACPI parsing, ABI decoding, the guest page-table walker, and hypercall input handling; later the guest-visible surfaces | Nightly in CI (`fuzz.yml`), and locally with `cargo xtask fuzz` |
| Differential tests | The guest page-table walker against a reference model; Hyper-V fast paths in hv against the forwarded path | With the unit tests |
| Root test payloads | Bare-metal payloads booted as the root instead of Linux, in the style of kvm-unit-tests | QEMU scenarios |
| QEMU scenarios | End-to-end behavior under QEMU | On the development host under WHPX, with `cargo xtask qemu <name>`; the scenarios that don't need VT-x also run in CI under TCG |
| Stress tests | The `hvdrv` run loop under interrupt storms, reschedule IPIs, signals, and CPU hotplug; map and unmap while VP threads migrate | QEMU scenarios |
| Bare metal | Bring-up on the bare-metal test machine ([bare-metal.md](bare-metal.md)) | Manually, with the owner's approval |

`cargo xtask lint` runs clippy and `verusfmt --check`, and `cargo xtask trust-report` lists every `external_body`,
`assume_specification`, `#[verifier::external]` item, and external type specification, plus any `assume` or `admit`,
to compare against [TRUSTED.md](TRUSTED.md).

## QEMU scenarios

Each scenario is defined in `tests/scenarios/<name>.toml`: the QEMU arguments, the serial markers to expect, a
timeout, and the expected exit code. `cargo xtask qemu <name>` builds the ESP image, attaches the root disk, runs
QEMU (with WHPX, or with TCG for a scenario that doesn't need VT-x), captures both serial ports (hv on COM1, the
root on COM2), and maps the result to pass or fail. A test ends a run by writing a value to the `isa-debug-exit`
port, and QEMU exits with `(value << 1) | 1`. Hooks that make hv itself fail on purpose, such as an invalid-opcode
fault or a page fault in hv, are cargo features that scenarios enable and normal builds leave off.

CI runs the scenarios that don't need VT-x on hosted runners under TCG, starting with `boot-smoke`; KVM there hangs
OVMF too often to rely on (`docs/ci.md`). The scenarios that need VT-x run on the development host under WHPX,
because there's no self-hosted runner: a PR that affects one runs it and reports the result under "How verified".

| Scenario | Introduced by | Passes when |
|---|---|---|
| `boot-smoke` | `uefi-loader`, `hv-early` | hvloader starts hv; hv prints its banner and a BootInfo summary, then exits with the success code |
| `smp-smoke` | `smp-bringup` | All `-smp N` CPUs come online in hv; a mailbox + NMI-kick round trip works on every CPU |
| `vmx-root-payloads` | `root-test-payloads` | Every payload test passes on all CPUs: CPUID, MSR, port I/O, exceptions, NMI, MTRR writes, INIT/SIPI including re-INIT |
| `vmx-root-payloads-smt` | `root-test-payloads` | The same on four cores of two threads each, where hv parks one thread of each core and the root runs on the other |
| `root-azurelinux` | `linux-direct-boot`, `root-linux-boot` | Azure Linux 4 boots from its NVMe disk, on q35 with `intel-iommu`, to `multi-user.target` with no failed unit, and a script from hv's ESP finds: every CPU online; no DMAR and no ACPI table with a bad checksum; the virtio and e1000e NICs getting DHCP addresses, the virtio disk reading; hv's pool reserved, and three quarters of the free RAM writable; each CPU taken offline and brought back. From M4 on, `hvdrv` also loads |
| `root-dma-isolation` | `root-linux-boot` | A device DMA aimed at an hv frame is blocked and reported by hv's VT-d fault handler |
| `root-poweroff` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then powers off: Linux enters S5, which hv lets through, and QEMU exits by itself |
| `root-reboot` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then reboots: the machine resets, the firmware boots hv again, and the root boots to `multi-user.target` a second time |
| `root-triple-fault` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then reboots by triple-faulting (`reboot=t`): hv logs the triple fault and takes its fatal path, which resets the platform, and under QEMU ends the run with 0x11 |
| `child-payload` | `libhv-hvctl` | `hvctl` runs a flat test payload through `hv-testvmm`; it prints and exits cleanly |
| `image-minimal` | `linux-child` | The minimal child's image boots under plain QEMU, without hv, on 2 CPUs: its init sees both online, prints its shell marker, and powers off |
| `child-linux` | `linux-child` | A minimal Linux child boots to its shell marker through OpenVMM, and powers off. In the root, a driver from hv's ESP starts it with `hvctl`, whose service runs OpenVMM with hv's backend, and relays its console to the root's COM2 |
| `child-linux-smp` | `linux-child` | As `child-linux`, on two VPs: the minimal child brings both of its CPUs online |
| `child-azurelinux` | `linux-child` | An Azure Linux 4 child boots via UEFI + VMBus to `multi-user.target`, from the root's second disk, which holds `cargo xtask images`' `child.raw`; `hvctl stop` stops it. `child-linux`'s driver runs it |
| `children-4x` | `child-tests` | Four concurrent children run a workload to completion |
| `lifecycle-churn` | `child-tests` | Repeated create/start/stop/destroy cycles leak no frames, per the ownership table |
| `isolation-negative` | `child-tests` | Cross-partition probes, malformed hypercalls, and invalid VP state are refused, and hv stays healthy |
| `windows-server` | `windows-child` | A Windows Server 2025 child reaches login (checked via EMS/SAC on serial); run manually or on a schedule |

`child-tests` also covers a child triple fault that stays isolated to that child, and a root reboot while children
run.

## Fixtures

- **ACPI tables** from QEMU's q35 machine with `intel-iommu`, and from real hardware: the bare-metal test machine
  once it's available, and the development host's tables captured on Windows with ACPICA's `acpidump`, which needs
  administrator rights and may not show DMAR while Hyper-V runs.
- **Memory maps** from QEMU and from real hardware, for the frame ownership tests.
- Fixtures from real hardware identify the machine: OEM IDs, model strings, serial numbers. The repository is
  public, so a real-hardware fixture is committed only after scrubbing: identifying strings replaced, and checksums
  fixed. Raw dumps stay local and are never committed.
- Fixtures are small binary files, marked binary in `.gitattributes`. Disk images and ISOs are never committed.

## Fuzzing

- `cargo-fuzz` targets cover ACPI parsing, ABI decoding, the guest page-table walker, and hypercall input handling.
- `fuzz/` holds the targets, as a workspace of its own outside the production crates. `cargo xtask fuzz <target>`
  builds and runs one in the build container on any host, `--list` lists them, and `--tmin` minimizes an input
  that failed (docker/README.md). `walker` compares hv-guest's translation and fetch with the reference model of its
  differential tests. `acpi-<table>` runs hv-acpi's parser of each table that hv reads, seeded with the tables of
  the QEMU fixtures.
- `fuzz.yml` runs every target in `fuzz/` nightly, sharing 20 minutes, and on demand; no pull request runs them
  ([CI](ci.md)).
- `fuzz/` depends on the crates that it fuzzes, so a change to their interfaces must keep its targets building, and a
  change to their dependencies changes `fuzz/Cargo.lock`: `cargo xtask lint` and `test` update it locally, and CI
  fails until it's committed.
- hv-partition's port doubles (`src/ports/mock.rs` and `src/ports/vps/mock.rs`) are the targets' too: `fuzz/` compiles
  them, so a port change that updates them keeps it building. Only the root's identity maps, whose failures a run turns
  on and off, have doubles of their own, in `fuzz/src/ports.rs`.
- The ACPI parsers must run for at least an hour without findings (`acpi-parse`).
- `perf-hardening` adds fuzzing of the guest-visible surfaces.
- Every finding becomes a regression test next to the unit tests.

## Windows guest images

The owner supplies a Windows Server 2025 evaluation ISO; it's never committed. The shortcut is to install it in a
local Hyper-V Gen2 VM: OpenVMM uses the same UEFI firmware (`mu_msvm`) and the same VMBus devices, so the installed
disk boots under OpenVMM. Convert the disk to raw or VHD1, and enable EMS/SAC on the serial port for headless checks.

## Rules

- Every todo adds or updates the tests and scenarios its change affects ("Done when" in PLAN.md §9.4).
- Unit tests live in `foo/tests.rs`, integration and property tests in `<crate>/tests/`, scenarios in
  `tests/scenarios/`, payloads in `tests/payloads/`, and throwaway probes in `tests/probes/`.
