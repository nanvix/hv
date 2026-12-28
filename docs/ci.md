# CI

hv's CI runs on GitHub-hosted Ubuntu runners (`ubuntu-26.04`). There's no self-hosted runner, so the QEMU scenarios
that need VT-x run in the KVM lane, on the hosted runners whose CPUs are Intel's ([The KVM lane](#the-kvm-lane)), and
locally, under WHPX (docs/PLAN.md §2.1). Every check runs one `cargo xtask` command, so the same
checks run on a development machine.

## What runs when

| Workflow | Runs on | Jobs |
|---|---|---|
| `ci.yml` | Every pull request, whatever its base branch, and every push to `main`; on demand | `checks` (trust-report, lint, build, test, boot-smoke, exception-pf, vendor-refusal, missing-microcode, cpus-outside-hv, smi-switch-locked, smi-native, svm-probe, wrong-reads, svm-smoke, svm-guest, svm-root-smoke, svm-root-smi, svm-child-smoke, and hvloader, as steps), `verify` |
| `linux-artifacts.yml` | Pull requests that change `docker/`, `packaging/`, `images/`, `root/hvdrv/`, the root's tools (`root/hvctl/`, `root/hv-testvmm/`, `root/libhv/`), `crates/hv-abi/`, the `child-payload` scenario's payload and driver, `tools/versions.toml`, or the workflow, and pushes to `main` that change them; nightly at 04:37 UTC; on demand | `linux-artifacts` |
| `verify-stability.yml` | Nightly at 05:23 UTC; on demand, with its crates, variants, and base | `stability`, five jobs, then `table`, one table of their proof margins, on demand beside those of the branch's base ([below](#a-branchs-proof-margins)) |
| `fuzz.yml` | Nightly at 03:17 UTC; on demand | `fuzz`: every target in `fuzz/`, in turn ([testing](testing.md#fuzzing)) |
| `virt-hv.yml` | On demand, at a `nanvix/openvmm` commit | `virt_hv` and `openvmm_windows` |
| `kvm-lane.yml` | Nightly at 05:37 UTC; on demand, with its scenario lists | `images`, which builds the Linux images from the newest RPMs on `main`, then `lane`: six jobs, each of which runs its runner's vendor's scenarios under KVM ([below](#the-kvm-lane)) |
| `kvm-ept-repro.yml` | On demand, with its number of jobs | `repro`: 4 to 20 jobs, two at a time, each of which, on an Intel runner, runs a KVM selftest of nested EPT ([below](#the-kvm-ept-reproducer)) |

Draft pull requests skip the jobs of both pull-request workflows, which then report as skipped, and marking a draft
ready for review runs them. `main` requires `ci.yml`'s two checks, `checks` and `verify`, and resolved review
conversations.
`linux-artifacts` isn't required: its path filter keeps it from running on most pull requests, and a required check
that never runs blocks the merge.

The checks of `ci.yml`, each a step of the `checks` job but Verus, which has a job of its own:

| Check | Command | Passes when |
|---|---|---|
| `trust-report` | `cargo xtask trust-report` | There's no `assume` or `admit`; every trusted item has exactly one `docs/TRUSTED.md` entry, and no entry is stale; the verified crates keep their code inside `verus!`, and build only on workspace packages and Verus's crates; only the files that `docs/TRUSTED.md` lists use a restricted name, such as VMLAUNCH and its wrapper (T8) ([docs/TRUSTED.md](TRUSTED.md), "Policy") |
| `lint` | `cargo xtask lint` | rustfmt, clippy (`-D warnings`, every package on its own target, and a package with `lint-features` with each of its feature sets too), and verusfmt (the verified crates) are clean; so is actionlint (the workflows, and the local actions that they use) when everything is checked, as it is whenever `.github/` changes |
| `build` | `cargo xtask build` | hv (`x86_64-unknown-none`) and `hvloader.efi` (`x86_64-unknown-uefi`) build |
| `boot-smoke` | `cargo xtask qemu boot-smoke --accel tcg` | The `boot-smoke` scenario passes. TCG's CPU model is AMD's, with SVM, so hv picks SVM there, builds the root's NPT, and runs no root, since the scenario's kernel is a placeholder; the KVM lane's Intel jobs run it under VMX |
| `exception-pf` | `cargo xtask qemu exception-pf --accel tcg` | The `exception-pf` scenario passes: hv's test-pf hook reads an address that no page table maps, and hv's exception report gives the page fault, the registers, RIP's physical address through hv's page tables, and the bytes at RIP, read twice ([crash diagnostics](architecture/crash-diagnostics.md#the-bytes-at-rip)). Blocking since its clean days on `main` (below) |
| `vendor-refusal` | `cargo xtask qemu vendor-refusal --accel tcg` | The `vendor-refusal` scenario passes: on TCG's CPU model with the vendor `CentaurHauls`, which keeps SVM and nested paging, hv names the vendor and runs no root rather than take SVM, then stops as in `boot-smoke`. Blocking since its clean days on `main` (below) |
| `missing-microcode` | `cargo xtask qemu missing-microcode --accel tcg`, then `missing-microcode-allowed` and `missing-microcode-cpu1` | The three scenarios pass: on two CPUs that list none of the fixes against speculation that hv needs, hv refuses to start, and names what each lacks; with `hv.toml`'s development-only `unsafe_missing_microcode`, it warns instead and goes on; and it refuses too where CPU 1 alone lacks one ([testing](testing.md)). Blocking since its clean days on `main` (below) |
| `cpus-outside-hv` | `cargo xtask qemu firmware-loop --accel tcg`, then `too-many-cpus` | Both scenarios pass: hv's INIT stops a program that its test-firmware-loop hook wrote over the loop in which the firmware left the other processors, as the root could, and on 65 CPUs, one more than hv runs on, hv refuses to start ([testing](testing.md), #3107). Blocking since its clean days on `main` (below) |
| `smi-switch-locked` | `cargo xtask qemu smi-switch-locked --accel tcg` | The `smi-switch-locked` scenario passes: once QEMU's chipset has its switch for SMIs locked, hv can't move it, and says so. `boot-smoke` shows the open one ([testing](testing.md), #3123). Blocking since its clean days on `main` (below) |
| `smi-native` | `cargo xtask qemu smi-native --accel tcg` | The `smi-native` scenario passes: without hv, an SMI handler of the root test payloads' own changes the registers of the CPU that wrote to the SMI command port, or of another one, and each finds what it changed ([testing](testing.md), #3123). Blocking since its clean days on `main` (below) |
| `svm-probe` | `cargo xtask qemu svm-probe --accel tcg` | The `svm-probe` scenario passes: the runner's QEMU runs a guest under SVM with nested paging under TCG, which M8's SVM scenarios need ([testing](testing.md)) |
| `wrong-reads` | `cargo xtask qemu wrong-reads --accel tcg` | The `wrong-reads` scenario passes: the probe for the wrong reads under nested WHPX (#2590) runs for 10 seconds, with an L2 under SVM with nested paging on each of four CPUs, and ends with nothing read wrong ([testing](testing.md)). Blocking since its clean days on `main` (below) |
| `svm-smoke` | `cargo xtask qemu svm-smoke --accel tcg` | The `svm-smoke` scenario passes: hv boots on four CPUs with SVM and nested paging and with 52-bit physical addresses, of which it uses the 48 that the root's NPT maps, and the SVM backend's stages pass as they land ([testing](testing.md)) |
| `svm-guest` | `cargo xtask qemu svm-guest --accel tcg` | The `svm-guest` scenario passes: every CPU runs a trivial guest through the VMRUN trampoline, the SVM backend's second stage |
| `svm-root-smoke` | `cargo xtask qemu svm-root-smoke --accel tcg` | The `svm-root-smoke` scenario passes: hv's real-mode test guest runs as the root under SVM, with test-root, the backend's third stage, which hv picks on TCG's CPU model, AMD's. Blocking since its clean days on `main` (below) |
| `svm-root-smi` | `cargo xtask qemu svm-root-smi --accel tcg`, then `svm-root-smi-stop` | Both scenarios pass: as hv's root under SVM, the payloads of `smi-native` give their SMI handler commands from one CPU and from two at once, and the handler finds the registers of the CPU that gives the command, and no other CPU's, and changes none that hv goes on with; and hv stops for an exception on a CPU that waits for a command only once the SMI is over ([testing](testing.md), #3123). Blocking since its clean days on `main` (below) |
| `svm-child-smoke` | `cargo xtask qemu svm-child-smoke --accel tcg` | The `svm-child-smoke` scenario passes: hv's test child runs through hv-vp's dispatch over hv-svm, and then the root as in `svm-root-smoke`, the backend's fourth stage. Under TCG, which loses the #DB deliveries that hv reflects into a data breakpoint, the child skips its #DB delivery loop, which WHPX and the KVM lane run. Blocking since its clean days on `main` (below) |
| `amdvi-boot` | `cargo xtask qemu amdvi-boot --accel tcg` | The `amdvi-boot` scenario passes: hv brings AMD-Vi up on QEMU's AMD IOMMU, and its real-mode test guest runs as the root over it under SVM, as in `svm-root-smoke`, finds the IOMMU's PCI function hidden through the configuration ports and ECAM, with hv reading back that the guest's port writes to it were dropped, and ends the run with a write to the function's ECAM page, which hv takes as a root failure. Blocking since its clean days on `main` (below) |
| `hvloader` | `cargo xtask qemu oneshot --accel tcg`, then `oneshot-fallback`, `oneshot-fresh`, `native`, `ladder`, and `watchdog-reset` | The six scenarios pass: hvloader follows the bare-metal ladder's one-shot and deletes it, falls back to its default configuration when a variant fails, clears the persistent log region's header for `fresh`, starts the root's kernel without hv in native mode, and, under `[ladder]`, boots its default stage, powers the machine off when that fails, and arms the platform's watchdog, which resets a machine that hangs ([testing](testing.md)) |
| `test` | `cargo xtask test` | The host tests pass |
| `verify` | `cargo xtask verify` | Verus verifies every verified crate ([docs/verification.md](verification.md)) |

On a pull request, `lint`, `build`, `test`, and `verify` cover only the packages that its changes can affect. They run
with `--affected HEAD^1`, which diffs the pull request's merge commit against its first parent, the base branch.
xtask maps each changed file to the package whose directory holds it, and adds every package that depends on one,
directly or not. The scenarios' manifests count as xtask's, since its tests load them. A change can't affect any other
package, so the narrower check loses nothing. A pull request that touches only `crates/hv-spec`, for example, lints,
tests, and verifies `hv-spec` alone; one that touches only `docs/` checks no package at all. Every package is checked
instead when the diff includes an input that they all share: `Cargo.lock`, the workspace's `Cargo.toml`,
`rust-toolchain.toml`, `tools/versions.toml`, `rustfmt.toml`, `clippy.toml`, `.cargo/`, `.github/`, or `xtask/`. That
also happens when git can't compute the diff. `cargo fmt --check` always covers the workspace, and `trust-report`,
`boot-smoke`, `exception-pf`, `vendor-refusal`, `missing-microcode`, `cpus-outside-hv`, `smi-switch-locked`,
`smi-native`, the SVM scenarios, and `hvloader` always run in full. Pushes to `main`, runs on demand, and the nightly
stability runs check everything.

The checks that build Rust share one job because hv shares the organization's 20 hosted job slots on GitHub Free,
and under contention a job waits far longer for a runner than it runs: over a day of pull requests (2026-12-02), each
of the six jobs that `ci.yml` had then waited a median 9.5 minutes (p90 32) and ran a median 0.4 to 0.8 minutes.
In one job, they queue once and share one setup and one compile cache. Each step runs even after another fails, so
a run shows every check's result, and the job's summary lists their outcomes. `boot-smoke` joined the job because it
never failed in that day's runs, so being required with the rest costs nothing; `svm-probe` and `svm-smoke` joined
it for M8, since each takes seconds and needs no job of its own, and so did `hvloader` for the bare-metal ladder's
loader. A scenario new to CI starts with `continue-on-error`: the summary shows its outcome, but a failure doesn't
fail the job until its first clean day on `main`, when a PR drops that and records the date here.
`svm-root-smoke` started so on 2026-12-07, and so did `svm-child-smoke`; `amdvi-boot` did on 2026-12-08, when #2124
had it run the root over AMD-Vi. `svm-root-smoke` and `amdvi-boot` had their first clean days on `main` the days they
started, and have blocked since 2026-12-21 (#2074): every run on `main` that ran them to the end since their
scenarios last changed, on 2026-12-17, had passed them, with clean days from 2026-12-18 on. Two runs cancelled by
hand are left out: neither finished `amdvi-boot`, and one passed `svm-root-smoke` first.
`vendor-refusal` started so on 2026-12-18 (#2534), and `exception-pf` on 2026-12-19 (#2578). `svm-child-smoke`,
`vendor-refusal`, and `exception-pf` also had their first clean days on `main` the days they started, and have
blocked since 2026-12-21 (#2706): every run on `main` that ran them to the end since they last changed, on 2026-12-19
for `svm-child-smoke` and `exception-pf` and on 2026-12-17 for `vendor-refusal`, had passed them, with clean days
from 2026-12-20 on. The two runs cancelled by hand fall in `exception-pf`'s and `vendor-refusal`'s windows, and one
of them passed both first. `wrong-reads` started so on 2026-12-22 (#2652), its first clean day on `main`, and has
blocked since 2026-12-23 (#2734): every run on `main` that reached it since it last changed, on 2026-12-22, had passed
it. Of the runs that were cancelled by hand on 2026-12-23, one had passed it first, and the others hadn't reached it.
`missing-microcode` started so on 2026-12-23 (#2794), its first clean day on `main`, and has blocked since 2026-12-24
(#2734): every run on `main` that reached it since its scenarios last changed, on 2026-12-23, had passed all three.
`cpus-outside-hv` (#3107) and `smi-native` (#3123) started so on 2026-12-25, their first clean day on `main`, and
`smi-switch-locked` and `svm-root-smi` (#3123) on 2026-12-26, theirs. All four have blocked since 2026-12-27 (#3221):
every run on `main` that reached them since what they run last changed had passed them. That was on 2026-12-25 for
`cpus-outside-hv`, and on 2026-12-26 for the other three, when #3224 gave `smi-native`'s case a check of an SMI by an
IPI.
Verus, the slowest check, keeps a job of its own.

A pull request that changes only documentation (`docs/`, `LICENSE`, and Markdown files outside every cargo package,
since rustdoc can include a package's own) skips `lint`, `build`, `test`, `boot-smoke`, `exception-pf`,
`vendor-refusal`, `missing-microcode`, `cpus-outside-hv`, `smi-switch-locked`, `smi-native`, the SVM scenarios,
`hvloader`, and the work of `verify`. Each job's first step after the checkout finds that out from the same diff, and
the jobs then report success, so the required checks still appear. Nothing in `lint` applies to documentation today.
`trust-report` always runs, because it reads `docs/TRUSTED.md`.

A new push to a pull request cancels the run that it supersedes. Each push to `main` gets a concurrency group of its
own, so that every merge commit gets a result: GitHub keeps only the newest pending run of a group, and a shared
group would drop the runs of merges that land close together.

`gh workflow run CI --ref <branch>` runs `ci.yml` on demand, on the branch's head. Like a push to `main`, the run
checks every package, does every job's work, and reports the same two checks, in a concurrency group of its commit.
It gives `main` a result when GitHub drops the event of a push, as it does during an Actions outage.

`verify-stability.yml` checks that the proofs don't depend on luck ([docs/verification.md](verification.md),
"Budgets and proof stability"). Its `stability` job runs `cargo xtask verify --margins` once under the default seed,
once with each of the Z3 seeds 1, 2, and 3 (`-- --smt-option smt.random_seed=<n>`), and once with one solver instance
per function (`-- -V spinoff-all`). Each run's summary lists the functions whose largest query is above 70% of their
crate's budget, and the run fails for one above 80% that no `above-margin` entry names. A failure shows up in the
workflow's runs: the proof is fixed before more code builds on it. The `table` job then puts the five runs' shares
into one table, and lists the functions that swing: those that take at least 40% under a variant, and at least 1.5
times their median over the five. The list never fails the run, but where such a proof lands is luck, so give it margin
before a change elsewhere takes it over 80% (#2913). On demand, the workflow measures a branch
([A branch's proof margins](#a-branchs-proof-margins)).

`linux-artifacts.yml` frees disk space on the runner, builds the build image with `cargo xtask build-image`, tests
`hv-abi` and `libhv` in it, and builds the RPMs with `cargo xtask rpms` (see [docker/README.md](../docker/README.md)). It uploads
`target/images/` as the `linux-artifacts` artifact, kept for 7 days: the image's package and toolchain list, the
RPMs, and the minimal child (`cargo xtask images --minimal-only`), which the KVM lane's images job takes. A cold
`kernel-hv` build takes 1 to 1.5 hours on the runner's 4 CPUs (59 to 94 minutes in its first three runs), so the
job's timeout is 3 hours, and the built RPMs are cached under a key that covers what `rpms.sh`
rebuilds for: the source RPM, the image's packages, and `packaging/rpm/kernel-hv`. A run whose inputs match an earlier
one's restores its RPMs and skips the build. `openvmm-hv` is cached the same way, keyed on OpenVMM's pinned commit
and toolchain, mu_msvm's release, the image's packages, and `packaging/rpm/openvmm-hv`, so the job checks out the
`third_party/openvmm` submodule, and a change to it runs the workflow. The packages float with the Azure Linux repositories, so expect a cold
build when they publish updates. The images join the artifact later.

`hvdrv` builds `hv-abi`'s modules into the kernel with the kernel's rustc (1.94.1), in edition 2021 and with warnings
as errors ([docs/r4l-notes.md](r4l-notes.md)), so the job builds and runs `hv-abi`'s tests the same way, and a change
to `crates/hv-abi` runs the workflow. If the cache has no `kernel-hv`, such a pull request skips the RPMs unless it
also changes another path that the workflow watches: `hv-abi` doesn't change `kernel-hv`, and rebuilding it would
take an hour. Its artifact then holds only the package list. A change to the root's tools (`root/hvctl`,
`root/hv-testvmm`, `root/libhv`, and the `child-payload` scenario's payload and driver) runs the workflow too, for
the `hv-tools` RPM, and skips the RPMs the same way, since it doesn't change `kernel-hv` either. `rpms.sh` builds
`hv-tools` after `kernel-hv`, so such a run doesn't build `hv-tools` either: the next run that builds the RPMs does,
at the latest the one that the pull request's merge starts, which, like the nightly one, always builds them. A
change to the tools' packaging (`packaging/rpm/hv-tools`) always builds the RPMs.

A push to `main` that changes one of the workflow's paths, a merge's, runs it too, so that the KVM lane, which
takes the newest run's artifacts on `main`, tests `main` with them. The run shares `main`'s concurrency group with
the nightly and dispatched ones, in which a newer run cancels an older one, so merges in a row cost one build: about
11 minutes with a warm cache, and up to 105 with a cold `kernel-hv` build. Its run on `main` also saves the RPM
caches where the pull requests' runs can restore them.

OpenVMM's `virt_hv` links `libhv`, and OpenVMM builds with its own toolchain (1.97.1, `[openvmm]` in
`tools/versions.toml`), so `libhv` builds with it as well as with `rust-toolchain.toml`'s (owner decision,
2026-12-01). The `lint` and `test` jobs cover the latter; this job runs `libhv`'s tests with OpenVMM's toolchain,
which the build image installs, whenever it runs: for a change to `root/libhv`, to `hv-abi` or `hvdrv-uapi` (in
`root/hvdrv`), which `libhv` uses, and nightly, which catches a dependency update in `Cargo.lock`.

`virt-hv.yml` checks OpenVMM's `virt_hv` backend, which lands on the `nanvix/openvmm` fork's `hv/main`
([OpenVMM integration](openvmm-integration.md)). GitHub doesn't run the fork's workflows "due to the scale of GitHub
Actions usage", until a maintainer turns them back on, so hv's repository runs the check on demand instead:
`gh workflow run virt-hv.yml -R nanvix/hv -f ref=<commit>` checks the fork out at the commit, and runs OpenVMM's
rustfmt and house rules (`xtask fmt --only-diffed`) on what the commit changes from the fork's `hv/main`, then
clippy (`-D warnings`), rustdoc and the tests of the crates below, with OpenVMM's toolchain and `--locked`. A `virt_hv`
pull request's body links the run on its head.

| Crate | The fork's part | Clippy and rustdoc | Tests |
|---|---|---|---|
| `virt_hv` | The backend | Yes | Yes |
| `openvmm_hypervisors`, with its `virt_hv` feature | `HvProbe`, which parses `--hypervisor hv:<params>` into an `HvHandle` | Yes | Yes |
| `openvmm_resources`, with its `virt_hv` feature | `HvResolver`, which makes `virt_hv`'s backend from an `HvHandle` | Yes | Yes |
| `hypervisor_resources` | `HvHandle`, the backend's resource | Yes | Yes |
| `hv1_emulator`, `hv1_hypercall` | Changes for `virt_hv`, such as the floor on the periods of periodic synthetic timers | No | Yes |
| `virt`, `membacking` | The contract of `PartitionMemoryMap`, which `virt_hv` implements and `membacking` calls | No | Yes |
| `virt_support_apic` | The local APICs that `virt_hv` emulates | No | Yes |

The hv code of `openvmm_hypervisors` and `openvmm_resources` builds only on Linux with their `virt_hv` features, which
the `openvmm` binary's `virt_hv` feature turns on, and only for x86_64 guests on an x86_64 host (`guest_arch` and
`guest_is_native`, from the runner's architecture while `OPENVMM_GUEST_TARGET` is unset). Otherwise it compiles out
without an error, and its tests don't run. Besides this run, only the `openvmm-hv` RPM's build compiles it, at the
commit that hv pins, so this run is the check of a fork pull request that changes how OpenVMM selects or configures
the backend, such as its `hv:` parameters. Clippy and rustdoc check the first four crates in one build with those
features, as the binary's `virt_hv` feature turns them on, but without the binary's default features. `virt_hv`'s
tests build with `hv1_emulator`'s and `hv1_hypercall`'s, without those features, and the next three crates' tests
build apart, with them. `virt`, `virt_support_apic` and `membacking` have no features, and their tests build apart
too, so that `membacking`'s dependencies don't change the features of `virt_hv`'s; on the x86_64 runner, their x86_64
and Unix code builds, as in the `openvmm` binary. The fork's own `hv-virt-hv.yml` runs these steps, but without the
three crates that select and configure `virt_hv` and the three shared ones, on its pull requests if its workflows come
back.

A second job, `openvmm_windows`, runs `cargo check --locked --target x86_64-pc-windows-msvc -p openvmm`
on a Windows runner (`windows-2025`) with the toolchain and protoc that `tools/versions.toml` pins
(`[openvmm] rust-toolchain`, `[protoc]`), which must be the versions that the commit's flowey uses, so a fork change
to either fails it until the pins follow. That's the binary that `tools\install-openvmm.ps1` builds for the Windows
children's images ([development setup](dev-setup.md)). `virt_hv` doesn't build on Windows, but the fork's changes to
OpenVMM's shared crates do. The job checks rather than builds, so a link error would show only in the script's
build. It started with `continue-on-error`, so that a failure showed in the run without failing it, and has blocked
since 2026-12-21 (#2085): it had passed at every fork commit that it checked out since its first run, on
2026-12-06, nanvix/openvmm#193's, nanvix/openvmm#199's, and nanvix/openvmm#200's among them. The run executes the
commit's build scripts and tests on `main`'s ref, in `main`'s cache scope, so neither job has a cache step, and so
they can't write cache entries that hv's CI would restore; dispatch it only on commits that the fleet wrote and that
you've read.

## A branch's proof margins
A dispatch of `verify-stability.yml` measures how much of its crate's budget each function of a branch takes, beside
the branch's base ([docs/verification.md](verification.md), "Budgets and proof stability"):

```
gh workflow run verify-stability.yml -R nanvix/hv --ref <branch>
gh workflow run verify-stability.yml -R nanvix/hv --ref <branch> -f crates='hv-spec hv-vp' -f variants=all
gh run list -R nanvix/hv --workflow verify-stability.yml --branch <branch>
gh run download <run> -R nanvix/hv -n margins
```

- **`crates`** names verified crates, separated by spaces. Without it, the run takes those that the branch's changes
  affect, as `ci.yml` does on a pull request; `all` is every one.
- **`variants`** is `nightly`, the nightly run's five, unless it's `all`: the default seed, seeds 1 to 13, and
  `-V spinoff-all`.
- **`base`** is the branch or commit to compare with, `main` unless it's given. The run measures the base too, at its
  merge base with the branch, so that what merged into `main` since isn't part of it, not even the branch itself if it
  merges while the run waits. A stacked pull request gives the commit where it left its parent,
  `-f base=$(git merge-base origin/<parent> HEAD)`, since the parent's branch may be gone once a waiting job starts.

The run's summary has one table, and so has its artifact `margins`: the functions that take more than 70% under a
variant, and those that moved by more than 2 points from the base, each with its largest query under every variant.
A line above it names what wasn't compared, for want of the base's shares. The branch's functions that swing come
below it, as in the nightly run. The artifacts `margins-<n>` hold all functions' shares. The run fails as the nightly
one does, for a function of the branch above 80%, or a proof that fails; the base's shares never fail it. It isn't
among the pull request's checks.

A run takes five jobs whatever its variants, and each of them waits for the same job of the runs before it. So
dispatched runs together take at most five runners from CI, and one more for the minute that making a table takes.
GitHub refuses the inputs on a branch without them: merge `main` into it first. A branch that changes the pinned
Verus is measured without its base, whose vstd that Verus refuses.

## Tools and caches
- The Rust toolchain is the one `rust-toolchain.toml` pins. Verus, verusfmt, and actionlint are the Linux releases
  that `tools/versions.toml` pins, checked against their pinned SHA-256 digests. QEMU and OVMF are Ubuntu's; the
  `checks` job's QEMU step prints their versions. The KVM lane's AMD jobs build their own QEMU
  ([The AMD jobs' QEMU](#the-amd-jobs-qemu)).
- The workflows install Ubuntu's packages through `.github/actions/apt-install`. `apt-get update` exits 0 even when
  it fetched only part of the package lists, and the install then can't locate a package, so the action updates
  the lists again and retries, three attempts in all, and then fails naming the packages that apt still can't
  locate. It prints the installed packages' versions.
- Each job has its own cargo cache, keyed on `rust-toolchain.toml` and `Cargo.lock`; Verus and verusfmt are cached
  by digest, and actionlint (2 MB) downloads on each run. Pull requests start from `main`'s caches, and only runs
  on `main` save cargo caches: a pull request's own entries, one per job, would fill the repository's 10 GB of
  caches, and GitHub would evict `main`'s, the `kernel-hv` RPMs among them. `virt-hv.yml`'s jobs have no cache: they
  run another repository's code in `main`'s scope.
- `fuzz.yml` keeps two caches, which only its runs on `main` save. The nightly toolchain, cargo-fuzz, and the build
  of `fuzz/` (about 1 GB) are one entry, keyed on `[fuzz]`'s pins and `fuzz/Cargo.lock` and saved only when that key
  is new, so no other pin's change drops it. The corpora, a few MB that can't be rebuilt, are saved after every run
  under a prefix that no pin changes, so they keep growing.
- The workflows get a read-only token and no secrets, and every action is pinned by commit SHA.

## Reproducing CI locally
On the Windows development machine, with the tools installed under `%LOCALAPPDATA%\hv\tools`
(`docs/dev-setup.md`):

```powershell
cargo xtask trust-report
cargo xtask lint
cargo xtask build
cargo xtask test
cargo xtask verify
cargo xtask qemu boot-smoke --accel tcg   # CI's accelerator; the default is WHPX
cargo xtask qemu vendor-refusal --accel tcg  # no root on another vendor's CPU with SVM, as in CI
cargo xtask qemu missing-microcode --accel tcg  # hv refuses a CPU without the fixes, as in CI
cargo xtask qemu missing-microcode-allowed --accel tcg
cargo xtask qemu missing-microcode-cpu1 --accel tcg
cargo xtask qemu firmware-loop --accel tcg  # no code of the root's outside hv, as in CI
cargo xtask qemu too-many-cpus --accel tcg
cargo xtask qemu svm-probe --accel tcg    # nested SVM under TCG, as in CI
cargo xtask qemu wrong-reads --accel tcg  # the wrong-reads probe under TCG, as in CI
cargo xtask qemu svm-smoke --accel tcg    # hv on four SVM CPUs under TCG, as in CI
cargo xtask qemu svm-guest --accel tcg    # a guest on every SVM CPU, as in CI
cargo xtask qemu svm-root-smoke --accel tcg  # the root under SVM, as in CI
cargo xtask qemu svm-child-smoke --accel tcg  # a child under SVM, then the root, as in CI
cargo xtask qemu oneshot --accel tcg      # hvloader's one-shot, as in CI
cargo xtask qemu oneshot-fallback --accel tcg
cargo xtask qemu oneshot-fresh --accel tcg
cargo xtask qemu native --accel tcg       # hvloader's native mode, as in CI
cargo xtask qemu ladder --accel tcg       # hvloader under [ladder], as in CI
cargo xtask qemu watchdog-reset --accel tcg
cargo xtask verify -- -V spinoff-all      # one of the nightly stability runs
cargo xtask test --affected origin/main   # a pull request's scope: what your branch's changes affect
```

CI hands xtask its tools through `HV_VERUS_DIR`, `HV_VERUSFMT_DIR`, `HV_ACTIONLINT_DIR`, and `HV_QEMU_DIR`; set
them to use other installs. CI's QEMU (Ubuntu's, 10.2 today) differs from the QEMU for Windows build that
`tools/versions.toml` pins, and so does the KVM lane's AMD jobs' (11.2).
CI leaves Verus at one solver thread per CPU; on a shared machine, `HV_VERUS_THREADS=<n>` or `--threads <n>` limits
it.

The Linux-artifact job runs `cargo xtask build-image` and `cargo xtask rpms`, as a development machine does, with
`HV_CACHE_DIR` so that its cache is a directory that CI can save.

## QEMU on hosted runners
CI runs QEMU under TCG, even though hosted runners have KVM. An evaluation on 2026-12-01 sampled 24 runners (22 on
Azure and 2 on AWS; 18 AMD EPYC and 6 Intel Xeon):
- `/dev/kvm` was present on all of them, with nested virtualization: SVM on the AMD runners, VMX on the Intel ones;
- under KVM, OVMF hung early in 33 of 172 boots, with one or two CPUs, and with or without `intel-iommu`;
- under TCG, all 52 boots passed, and they were as fast: about 1.4 s for `boot-smoke`'s payload.

Scenarios that don't need VT-x therefore run in `ci.yml` under TCG. Those that need it run in the KVM lane (below),
and locally: TCG can't emulate VT-x, and most runners are AMD. Boots under KVM hung until OVMF's variables went
read-only (below).

### KVM

OVMF's hangs came from its writes to the flash that holds its UEFI variables, under nested KVM: hung boots stopped
at the boot manager, or in hvloader's `SetVariable`. A probe on 2026-12-05 (#1695) found no hang in 142 boots on
Intel Xeon and AMD EPYC runners with the variables read-only. With them writable, about 30% of the Intel runners'
boots hung, up to 60% on one runner, and 5% to 30% of the AMD runners', depending on SMM. hv's nine scenarios that
need no Linux image, seven of them VT-x ones, passed on the Intel runners. The root payloads passed without their
`nested` word, whose MONITOR check expects WHPX's forced MWAIT and MONITOR exits.

`cargo xtask qemu <scenario> --accel kvm` boots so, on a Linux host:
- the guest gets the host's CPU (`-cpu host`), and a scenario that needs VT-x or SVM runs only where the host's KVM
  nests it: the host's CPUs have the flag, and KVM's module has `nested` on;
- OVMF's variables are read-only, so OVMF and hvloader go on without saving them, and xtask refuses the scenarios
  that need them to persist from one boot to the next (`persistent-variables`);
- where the host's CPUID lists no IBPB, the scenario's hv.toml gets `unsafe_missing_microcode = true`, without which hv
  refuses to start there, and xtask says so (`tests/scenarios/README.md`). The hypervisor below the runner hides the
  CPU's fixes against speculation so on every kind of runner that the lane has met but the Xeon 6975P-C. So hv sets
  IA32_SPEC_CTRL (401H there, IBRS and BHI_DIS_S) and uses IBPB on that model alone, and a green run that drew none
  says nothing about the two. Local runs under WHPX on an Intel host test the two where their virtual CPU lists the
  fixes; hv's `mitigations:` lines say what it uses. The rest differs on the lane too: hv picks VERW on the
  6975P-C and on AMD's models, but not on the lane's other Intel models, the 8370C, the 8573C, and the 6973P-C, where
  it clears the branch history with a loop instead of BHI_DIS_S. `vmx-smoke` takes VERW and a loop on all of Intel's;
- a scenario's `kvm-cpu-flags` change the CPU that hv sees (`-cpu host,<flags>`), as
  `vmx-root-payloads-no-spec-ctrl`'s hide IA32_SPEC_CTRL and `svm-root-smoke-wide`'s give it 52-bit physical
  addresses, and the other accelerators refuse such a scenario;
- a boot from the ESP whose COM1 shows nothing of hvloader's within 30 s is a firmware hang: xtask boots again, up to
  three boots in all, and says "retrying after a firmware hang (2 of 3)". The hung boot's COM1 stays as
  `hv.firmware-hang-<boot>.log`. Nothing after hvloader starts is retried.

### The KVM lane

`kvm-lane.yml` runs hv's scenarios with `--accel kvm` on hosted runners, whose KVM nests VMX on the Intel CPUs
(about 28% of jobs in the probe: Granite Rapids and Emerald Rapids) and SVM on the AMD ones. Each of its six jobs
reads its runner's vendor, and runs the lane's VMX scenarios on an Intel runner, or its SVM ones on an AMD runner,
those that need no Linux image and then those that boot the images (below), with QEMU's own edk2 build at the
runner's QEMU version (the runner's OVMF if the download fails); the AMD jobs run a QEMU of their own, with its edk2
build ([below](#the-amd-jobs-qemu)). Six jobs give a run about 86% odds of at least one
Intel job, so a run without one is dispatched again:
`gh workflow run kvm-lane.yml -f vmx='<scenarios>' -f svm='<scenarios>' -f images='<scenarios>' -f svm-images='<scenarios>'`
(an empty list takes the lane's own, and `none` runs none of it). Each
job's summary names its CPU, the hypervisor below the runner, as its kernel log names it (so far Microsoft Hyper-V
below the Xeon Platinum 8573C and 6973P-C runners and the AMD EPYC ones, and KVM below the Xeon 6975P-C ones), its
QEMU and the firmware, and each scenario's result and firmware retries. On the 8573C runners, `map-stress` fails
now and then on a stale read or write, which a trace of the runner's KVM placed below hv ([testing](testing.md),
"Stale translations in map-stress"), and which a KVM selftest without hv reproduces
([below](#the-kvm-ept-reproducer)). Only the 6975P-C runners show protection keys (PKU) to hv's root, as the root
payloads' `control` case finds, so the `world` case's PKRU checks, and the `translate_long` case's, run on their jobs
and skip on the 8573C, 8370C, and 6973P-C jobs, and on the AMD EPYC ones, which run `svm-root-payloads`. Its artifact
holds each scenario's serial logs, a hung boot's among them, xtask's output, and HVRESULTS, whose records `hv-bm-replay`
reads; a failed `root-smoke`'s `root.log` names the check that failed and the CPU that found it ([testing](testing.md),
"root-smoke's failures"). The Intel jobs don't check `root-smoke`'s CR0.CD marker (`[serial] kvm-skip`): KVM's nested VMX
loads L1's whole CR0, CD included, from vmcs12's host CR0 at each VM exit that it emulates (`load_vmcs12_host_state`),
where a VM exit leaves CR0.CD and CR0.NW as they are (SDM Vol. 3C, section 28.5.1), so an AP's next exit clears the
CD that hv set before the INIT that logs it (#2541). WHPX and hardware still check it.
On the 8573C runners, `root-smoke`'s guest failed one of its checks after the APs' INIT in 2 of their 12 runs on
`main` from 2026-12-06 to 2026-12-19, and in none of the 28 on the lane's other Intel runners, counting each run's
latest attempt (with the earlier attempts of the two runs that were re-run, 2 of 15 and none of 31): the one that
named its check named 0x33, that an AP's DR0 to DR3 are 0 after INIT, and the other came before checks were named.
hv's INIT clears the four registers and writes them to the processor before the AP's next entry, which doesn't load
them, and the check passed in 100 of 100 runs nested under WHPX and in 180 of 180 under KVM nested on Hyper-V, on the
Intel host, so the values come from below hv (#2193), as `map-stress`'s stale reads on the same runners do; which
layer below hv they come from isn't known. The check stays strict on every runner, and a new failure is investigated
as any other.
On a Xeon 6973P-C runner, `vmx-root-payloads` failed one or both of two checks of its `world` case in 3 of 36 boots
(lane run 51565638186), once with `main`'s hv and twice with a branch's: "the VP reads its own CR2, DR0 to DR3, and
DR6, not the root's" and "the root gets its own CR2, DR0 to DR3, and DR6 back". By a review and a model of how hv
switches these registers, that comes from below hv too, though no test without hv has shown it yet (#2193). So when a
job on a 6973P-C runner fails nothing but these two checks, in `vmx-root-payloads`, `vmx-root-payloads-smt`, or
`vmx-root-payloads-smt-on`, which run the same case, rerun it, and note the run on #2193. The checks stay strict: on any
other runner, or beside any other failure, it's a new failure, to be investigated as any other.
The lane runs one run at a time, three jobs at once, so that it doesn't starve `ci.yml` of the
organization's job slots, and not on pull requests. The runs that wait for it queue in order (`queue: max`), where
by default each new run would cancel the one that waits, whoever dispatched it; GitHub cancels a run that finds 100
waiting. A run takes this from its own branch's `kvm-lane.yml`, so the queue has a group of its own, `kvm-lane-queue`:
in the old one, `kvm-lane`, a run from a branch that predates the queue cancelled a running run that had come
through the queue. Such a branch's runs still replace each other's, and can run alongside the queue's, so dispatch
from a branch that has `main`'s lane. A scenario new to the lane starts in `kvm-lane.yml`'s `NONBLOCKING`: the job's
summary shows its failures as non-blocking, and they don't fail the job, until its first clean day on `main`; a PR
then takes it out of the list and records that date here. `svm-guest`, which `ci.yml` runs under TCG, joined the SVM
list so on 2026-12-06. `root-reboot-children` joined the image list so the same day: the root resets within one QEMU
run, which keeps hvloader's variable, so the scenario needs no persistent variables. `child-tests-stick`, which runs
the bare-metal stick's child tests as its runner does (docs/bare-metal.md, "Tests"), joined it on 2026-12-06 too, and
`child-linux` and `child-linux-smp` did so the same day, once their minimal child ticked at 100 Hz, and
`child-linux-concurrent` too, once its three such children were up in a trial. `child-restart`, which runs hvctl's
restarts on a guest's reset under hv, joined it the same day. `svm-root-smoke`, then non-blocking in `ci.yml`, joined
the SVM list on 2026-12-07, and so did `svm-child-smoke`, whose AMD runners run its #DB delivery loop, which TCG
skips. `svm-root-payloads`, the root test payloads under SVM, whose world case runs a child's VP through DispatchVp
over `hv-svm`, joined the SVM list once lane run 48159874880 had passed it on all four of its AMD jobs (#2152); it
boots no Linux, so it didn't wait for #2144. `svm-root-azurelinux`, the Azure Linux root under SVM, joined the AMD
jobs' image list once the root's CPUID view stopped reporting the TSC-deadline timer, whose MSR AMD's table denies
(#2144). `child-linux-hv1`, the minimal child with OpenVMM's HV#1 interface, whose VP index and reference time hv
answers, joined the image list on 2026-12-15, once `main`'s RPMs had OpenVMM's opt-ins for them;
`svm-child-linux-hv1`, its twin under SVM, waited for stage B (below). `svm-child-azurelinux`, `child-azurelinux`
under SVM, an HV#1 child booted through UEFI from a disk on VMBus, joined the AMD jobs' image list non-blocking
(#2553) once a manual trial, lane run 50344162957 at 62bdce32f, had run it on its five AMD jobs, with each of hv's
builds through `svm-images`. With hv's release build, it passed on all five, its firmware through DXE where
`child-azurelinux`'s isn't on the Intel jobs (below): the firmware handed off to the kernel at 51 to 98 s on OpenVMM's
clock, and the child was up 148 to 294 s after the driver started it. With hv's dev build, which the list runs, it
passed on the three EPYC 9V74 and 9V45 runners, the child up in 179 to 205 s; on both EPYC 7763 runners, the firmware
overflowed its DXE stack (`PAGE FAULT STACK OVERFLOW`) at 7 and 8 s on OpenVMM's clock, and the child triple-faulted, as
`child-azurelinux`'s did on the 8573C runners with that build (below). That overflow is why it joined non-blocking,
and it stays so for the firmware's timer path, #2108's, as does `svm-child-azurelinux-stagea`: a clean day without an
overflow doesn't settle that.
`children-4x`, four minimal children
that each power off on their own while all four run, joined the image list non-blocking on its own PR (#2396),
before any lane run of it. `svm-root-dma-isolation`, the root
payloads' DMA case under SVM over QEMU's AMD IOMMU, joined the SVM list once the AMD jobs had a QEMU that it runs on
([below](#the-amd-jobs-qemu)) and lane runs 49995299371, 49997997978, and 50000442379 had passed it on all their AMD
jobs (#2335). `exception-ud`, whose report gives the bytes at RIP, read twice, joined both the VMX and the SVM lists
non-blocking (#2570), before any lane run of it; `ci.yml` runs `exception-pf`, whose report gives them too, under TCG.
`svm-root-smoke-wide`, `svm-root-smoke` on a CPU with 52-bit physical addresses, joined the SVM list non-blocking
(#2901).
`vmx-root-smi` and `svm-root-smi`, whose root gives an SMI handler of its own commands, joined the VMX and the SVM list
non-blocking (#3123).
`too-many-cpus`, on 65 CPUs, one more than hv runs on, left the VMX list for `ci.yml` (#3107): a Xeon 8370C runner
passed it, but on a Xeon 6975P-C one, KVM failed VM entries (`hardware error 0x7`) before hv started, in each of three
boots ([run 51675053560](https://github.com/nanvix/hv/actions/runs/51675053560)).
The scenarios with `hv.toml`'s `smt` set (#2399) joined non-blocking with it: `smp-smoke-smt-on`,
`smp-smoke-smt-no-level`, and `vmx-root-payloads-smt-on` the VMX list, `svm-root-payloads-smt-on` the SVM list,
`children-smt-on` the image list, and `svm-children-smt-on` the AMD jobs' image list, which `svm-smt-split` joined
non-blocking too, with hvdrv's check that Linux pairs each core's threads (#2735). `hvctl-raise`, whose hv raises
each of hv-ctl's MSI-X entries for `hvdrv`'s vectors to deliver (#2613), joined the image list non-blocking.
`child-events`, whose two bare-metal children take OpenVMM's NMIs and level-triggered interrupts, one in each stage
(#2805), joined it non-blocking too, and `svm-child-events`, its twin under SVM, the AMD jobs' image list.
`child-linux-snapshot`, which saves two running Linux children, one in each stage, and restores them, and
`child-snapshots`, which does so to bare-metal children while something waits for their CPUs, joined the image list
non-blocking, and their twins `svm-child-linux-snapshot` and `svm-child-snapshots` the AMD jobs' image list (#2980).
`child-linux-apic-timer`, whose two minimal children tick in their APIC timers' one-shot and periodic modes, joined it
non-blocking too, and its twin `svm-child-linux-apic-timer` the AMD jobs' image list (#2803).
`child-machine-check`, in which QEMU's monitor raises a machine check while a child runs, joined the VMX list
non-blocking, and its twin `svm-child-machine-check` the SVM list (#3183).
`svm-guest`, `root-reboot-children`, `child-tests-stick`, `child-restart`, and `svm-root-smoke` have blocked since
2026-12-21 (#2074). Their first clean days on `main` were 2026-12-06 for `svm-guest`, which that day's nightly passed
on all six of its AMD jobs, 2026-12-07 for `child-tests-stick`, `child-restart`, and `svm-root-smoke`, and 2026-12-08
for `root-reboot-children`, after the 2026-12-07 nightly's failure. Every lane run on `main` in the window that
counts passed each of them on every job that ran it, in every attempt: the 7 days before for `svm-guest`; since its
scenario last changed, on 2026-12-17, for `svm-root-smoke`; and for the other three, since #2626 changed their
drivers' shared `lib/hv-test.sh` on 2026-12-20, three runs with that day's nightly.
`svm-root-azurelinux` and `exception-ud` have blocked since 2026-12-21 too (#2706). Their first clean days on `main`
were 2026-12-17 for `svm-root-azurelinux`, which that day's nightly, its first, passed on all six of its AMD jobs,
and 2026-12-19 for `exception-ud`, which that day's nightly and a dispatch before it passed on all their jobs, of
both vendors; every lane run on `main` since they last changed, on 2026-12-17 and 2026-12-19, passed them on every
job that ran them, in every attempt.
`svm-root-payloads`, `svm-root-dma-isolation`, `child-linux`, `child-linux-concurrent`, and `children-4x` have
blocked since 2026-12-21 as well (#2706). Their first clean days on `main` were 2026-12-07 for `child-linux` and
`child-linux-concurrent`, which that day's nightly passed on its one Intel job, 2026-12-17 for `svm-root-payloads`
and `svm-root-dma-isolation`, which that day's nightly, their first run on `main`, passed on all six of its AMD jobs,
and 2026-12-18 for `children-4x`, which that day's nightly, the first to run it, passed on all three of its Intel
jobs. They last changed on 2026-12-21, the root payloads with #2689 and the minimal children's driver with #2696, and
the lane's first run on `main` since, that day's nightly, passed them on every job that ran them, in every attempt:
the two SVM scenarios on its five AMD jobs, and the other three on its one Intel job. `child-linux-smp`, whose record
was as clean from 2026-12-07 on, stayed non-blocking until 2026-12-24 (below): in that nightly, on a 6975P-C runner, the
first there with OpenVMM's release 14, its child was up only after 436 s, against 77 to 136 s on that model before, and
logged an RCU stall (#2715). That child ran in stage A, as `child-linux-smp-stagea`'s does now, which stays
non-blocking for that reason: in the nightly of 2026-12-23, its child was up after 112, 133, and 381 s on three 6975P-C
runners.
`smp-smoke-smt-on` has blocked since 2026-12-23 (#2734). Its first clean day on `main` was 2026-12-22,
when that day's nightly, the lane's first run on `main` since it joined, passed it on both of its Intel jobs.
`smp-smoke-smt-no-level`, `children-smt-on`, `svm-children-smt-on`, `svm-smt-split`, `hvctl-raise`, `child-events`,
`svm-child-events`, `svm-child-linux-smp-stagea`, and `svm-child-linux-hv1-stagea` have blocked since 2026-12-23 too
(#2734). That day's nightly was the first on `main` to run them since what each of them runs last changed, and passed
them on every job of their vendor: three Xeon 6975P-C ones, and an EPYC 9V74 and two 9V45 ones, with no EPYC 7763. It
was their first clean day on `main`, but for the first three, which the nightly of 2026-12-22 had passed on every such
job.
`child-linux-smp`, `svm-child-linux`, `svm-child-linux-smp`, `svm-child-linux-hv1`, the lane's `svm-child-smoke`,
`svm-root-smoke-wide`, `vmx-root-payloads-smt-on`, and `svm-root-payloads-smt-on` have blocked since 2026-12-24
(#2734). That day's nightly was the first on `main` to run them since what each of them runs last changed, and passed
them on every job of their vendor: a Xeon 6975P-C one and two 8573C ones, and an EPYC 7763, a 9V74, and a 9V45 one.
Their first clean days on `main` were 2026-12-07 for `child-linux-smp` and `svm-child-smoke`, 2026-12-22 for the two
with the root payloads, and 2026-12-24 for the other four. `svm-child-smoke` had stayed non-blocking for #2130, which
closed on 2026-12-22.
`child-linux-snapshot` and `svm-child-linux-snapshot` have blocked since 2026-12-24 too (#3014): that day's nightly, the
first run on `main` that had them, passed them on every job of their vendor. It was their first clean day there.
`child-linux-apic-timer`, `child-snapshots`, `svm-child-linux-apic-timer`, and `svm-child-snapshots` have blocked since
2026-12-25 (#3014). A dispatch on `main` that morning, run 51741145200, was the first run there with two fixes of the
day before, and passed them on every job of their vendor: a Xeon 8573C and a 6973P-C one, and two EPYC 9V74, a 7763, and
a 9V45 one. The fixes are #3062, for the timer pair's checks, which had failed on slow Intel runners (#3013), and #3059,
for a child's last line, which could get lost when it powers off (#3052). Their first clean day on `main` was
2026-12-24, but for `child-linux-apic-timer`, which failed on a Xeon 6975P-C in that day's nightly, before the fixes:
its first was 2026-12-25. The dispatch drew no 6975P-C, but with #3062's checks, the scenario had passed all 81 of its
boots there in lane runs 51607633481 and 51629556594.
`child-linux-hv1` has blocked since 2026-12-25 too (#3218). It had stayed non-blocking for the slow exits of the Xeon
6975P-C runners (#2374), where it last missed its limit on `main` on 2026-12-20. The nightly of 2026-12-24 and that
dispatch, the only runs on `main` since what it runs last changed, passed it on all five of their Intel jobs, one of
them on a 6975P-C. Its first clean day on `main` since that change was 2026-12-24.
`vmx-root-smi`, `child-machine-check`, `svm-root-smi`, and `svm-child-machine-check` have blocked since 2026-12-27
(#3221). The nightly of 2026-12-26, run 51943871566, the first run on `main` that had them, passed them on every job of
their vendor, two Intel ones and four AMD ones. It was their first clean day there. The nightly of 2026-12-27, run
52105378625, passed them too, on four Intel jobs and two AMD ones.


The lane's `images` job builds the Linux images once per run, on any runner, before the other jobs start. It downloads
the artifact of the latest successful `linux-artifacts` run that `main`'s schedule, a dispatch, or a push to `main`
started, never a pull request's, whose head branch a fork can name `main` too (a fork's pushes run in the fork), and
runs `cargo xtask images --rpms` on its RPMs, with `--minimal` on its minimal child, so that no job builds a kernel
([docker/README.md](../docker/README.md)). Its summary names that run and the commit that it built the artifacts
from. The jobs take the images as a one-day artifact, whose disks are compressed with zstd, decompress them sparse,
and boot them as snapshots. Every Intel job runs the whole image list, as it does the VMX list, so a run with two Intel
jobs, often of two models, boots the images on both, for up to about 270 minutes each. `-f images='<scenarios>'` names
the Intel jobs' image-based scenarios, and `-f images=none` with `-f svm-images=none` builds no images, for a quick run
of the other lists (the AMD jobs' list, `svm-images`, holds `svm-root-azurelinux`, `svm-child-azurelinux`,
`svm-child-azurelinux-xapic`, `svm-child-linux`, `svm-child-linux-smp`, `svm-child-linux-hv1`,
`svm-child-linux-smp-stagea`, `svm-child-linux-hv1-stagea`, `svm-child-azurelinux-stagea`, `svm-children-smt-on`,
`svm-smt-split`, `svm-child-events`, `svm-child-linux-snapshot`, `svm-child-linux-apic-timer`, and
`svm-child-snapshots` by default); a name with `:release`, such as `child-azurelinux:release`, boots hv's release
build. The lists that need no images run even when the images can't be built or downloaded; a job then fails, with its
image-based scenarios listed as not run. Neither the images nor the scenarios' disks go into `setup-rust`'s cache.

A scenario's time limit on the lane, `kvm-timeout-secs` or else `timeout-secs`, must outlast the root's boot and its
driver's own waits, so that the driver can still say what failed, and a job's own limit must outlast all of its
scenarios'. `isolation-probes`, `map-stress`, `root-reboot-children`, and `child-tests-stick` have had 600 s each since
2026-12-24, 900 s before: on the Intel jobs from 2026-12-16 to 2026-12-23, none of their runs took more than 73 s.

The images job builds what the run's configurations in `images/` name, from the RPMs of the last `linux-artifacts`
run on `main`. The root's kernel and tools come from those RPMs too (hvdrv, hv-tools' hvctl, their tests, and
OpenVMM), while hv and the scenarios' scripts come from the run's ref. A merge that changes one of their inputs starts
a `linux-artifacts` run (above), but a lane run that starts before that run ends takes the older artifacts: a package
that the merge adds to `images/` then fails the job, and a change to hv's interface with one of the tools runs
against the older tool, which may not match it. So the job diffs the paths that `linux-artifacts.yml` watches between
the artifacts' commit and the run's, `main`'s for a scheduled run, and when one differs, it warns, and its summary
lists the changed files. Such a run says nothing about the change: run the lane again once `linux-artifacts` has
finished on `main`.

Linux children are slow on the lane. Under the hosted runners' nesting (KVM in an Azure VM, then hv, then the
child, which the root's OpenVMM serves), each of a child's exits that goes to the root, every external interrupt on
its CPU among them, is a switch to the root and back of about 340 VMCS accesses, each of which hv's VMREAD or
VMWRITE makes an exit to the runner's KVM. `child-perf`'s medians there (run 47624504950) were 1.4 to 1.7 ms for a
CPUID exit, which hv completes, and 2.9 to 3.6 ms for a port or MMIO exit, which goes to the VMM. Each of a child's
timer ticks costs it a few such exits, and until its TSC's clocksource takes over at boot, its time moves only with
the ticks that come. At x86_64_defconfig's 1000 Hz, the minimal child got 22 to 70 ticks a second, and after its APIC
timer's calibration it often stalled: `child-linux` was up within 1200 s on 3 of 8 Intel jobs (runs 47624504950,
47634196453, and 47636020742). So the minimal child ticks at 100 Hz, its console is quiet, and it's given its TSC's
rate ([Linux images](linux-images.md)): trial run 47647149539 then had `child-linux` up in 33 s and
`child-linux-smp` in 71 s, and trial run 47652000911 had them up in 49 s and in 130 to 158 s on two more Intel jobs.
Both are in the lane's image list, and under KVM they still wait longer (`kvm-timeout-secs`, 900 s, and their
driver's `timeouts-kvm-short.sh`, twice as long). So does `child-linux-concurrent`, whose three minimal children
were up in 51 to 72 s on three Intel jobs of trial run 47657544003. On 17 Intel jobs of the lane's runs on main from
2026-12-10 to 2026-12-16, `child-linux` passed in 50 to 100 s, `child-linux-smp` in 61 to 171 s, and
`child-linux-concurrent` in 61 to 103 s. `children-4x` waits as they do too: the longest of its 34 runs there from
2026-12-16 to 2026-12-23 took 190 s. `child-linux-hv1`, whose child takes its TSC's rate from the HV#1 interface
instead, waits 4 times as long (`timeouts-kvm.sh`) and 1500 s: on 6 of those jobs it passed in 143 to 943 s, or
wasn't up after the driver's 1200 s. On the 6975P-C runners, it often wasn't up in time, whether hv or OpenVMM's
emulator answered its VP index and reference time (runs 49518040771 and 49526445484): each tick of its synthetic
timers, which the root's OpenVMM emulates in either stage, costs it several exits to the root, which are slowest there,
and leaves its CPUs little time for anything else. Times from before #2850 don't compare with later ones, though: the
child's init read three MSRs 2,000 times each then, and reads them 100 times now. Those reads took 146 to 419 s of the
338 to 562 s that its one-VP twin in stage B needed on three 6975P-C runners (lane run 50711824985). Since #2850, the
child has been up in time there in all 21 of its boots until 2026-12-25: after 637 s at most in stage B, in 20, and
after 337 s in stage A, in one (the first ten in runs 51248048143, 51261001543, 51304719876, and 51334073774). The boots
of 337 and 637 s also had an RCU stall. If it isn't up in time there again, #2374 has what's known.
`child-azurelinux` stays out
of the list, and a dispatch can still name it: its UEFI firmware is still in DXE when OpenVMM's watchdog fires, after
121 s, with or without a 50 ms floor on its synthetic timer's tick (runs 47619492533 and 47657544003). It still fails
with fast path 5 (#2457), where hv answers the firmware's MTRR reads, each of which still costs an exit that hv
completes, about 1.4 to 1.7 ms here if it costs what a CPUID exit does (above). At d766beedd, the firmware overflowed
its DXE stack (`PAGE FAULT STACK OVERFLOW`) at 89 and 105 s, on both Intel jobs of run 50305183506, Xeon Platinum 8573C
runners under Hyper-V. With hv's release build, on all three Intel jobs of run 50310218826, two Xeon 6975P-C runners
under KVM and a Xeon 6973P-C under Hyper-V, it was still in DXE when the watchdog fired, at 121.5 to 121.7 s, with no
overflow logged. Its log, the same on all three, ends where SynicTimerDxe, the driver of the firmware's 10 ms tick,
installs the timer protocol, and at the triple fault that followed, the 6973P-C's stack was about 5 KiB from the end
that the 8573C runners overran ([performance](perf.md#results)). The firmware's timer path is #2108's, and a remedy
for the lane #2093's. The lane is for VT-x validation, not performance (docs/PLAN.md section 7.6): the children's own
validation is under SVM on an AMD host, and on Intel hardware.

**The stage of a child.** Children run in stage B, OpenVMM's default, where hv keeps their local APICs (`vlapic-hv`),
unless their manifests ask for stage A, where OpenVMM keeps them (#2052). A run fails if a child runs in the other
stage. A scenario with a stage B child fails at once on an hv that doesn't report stage B, which `main`'s hv reports
since S15f (#2638). Any run fails at once if a child's OpenVMM logs an AP's fetch from the reset vector: a child whose
APs don't wait for their SIPIs usually comes up all the same, but it can also hang (#2692).

Before stage B was the default, the children that ran in it had scenarios of their own, named `-stageb`. The plain
scenarios have taken over those children and their checks. What the lane showed of them:
- **The minimal child without the HV#1 interface,** which reaches its APIC through the xAPIC page, now
  `svm-child-linux`'s and `child-linux`'s: it passed on all twelve AMD jobs of lane runs 51073602863 and 51076365980,
  and on all six Intel jobs of lane run 51079383846 (#2688).
- **The minimal children on two VPs,** without the HV#1 interface and with it, now `child-linux-smp`'s,
  `child-linux-hv1`'s, and those of their SVM twins: they passed on all six jobs of lane run 51248048143. The one with
  the interface was up after 87 and 172 s on two Xeon 6975P-C runners. Under SVM, both were up after 10 to 18 s.
- **The Azure Linux child under SVM,** now `svm-child-azurelinux`'s, which has a second VP since:
  - With hv's release build, its firmware overflowed its DXE stack on an EPYC 7763 in its first run, at 7.6 s on
    OpenVMM's clock, with SynicTimerDxe on the stack (lane run 50718447254). It hasn't since: the child passed on all
    ten AMD jobs of lane runs 50852309442 and 50858405240, three EPYC 7763 ones among them, where the firmware handed
    off to the kernel at 47 to 89 s.
  - With hv's dev build, which the list runs, its firmware overflows its DXE stack on some EPYC 7763 runners. On one
    VP, it did on the one of lane run 50838690633, and didn't on the four of 51062911604, 51253576343, and 51261001543.
    On two VPs, it did on all three of 51304719876, at 8 to 11 s, and didn't on the ones of 51261001543 and
    51351790043. The second VP doesn't seem to matter, though: what separates the boots that overflow from the others,
    with one exception, in either stage and with either build, is how fast the firmware runs from its start (#2914).
    Stage A's overflowed on all four EPYC 7763 runners that it had in these runs. It has overflowed on EPYC 9V74 runners
    since (lane runs 51428443096 and 51455439101). In the 206 boots timed until 2026-12-25, the firmware took more than
    3.79 s from its "set gpa for diagnostics" to its first `IoMmuLibInit` line in 45, all of which overflowed, as did 9
    of the 12 that took 3.68 to 3.79 s. Of the 149 faster ones, one did, after 3.55 s, and only at 26 s on OpenVMM's
    clock. So a fast start doesn't make an overflow a new fault, but another place would: all 55 so far logged
    `PAGE FAULT STACK OVERFLOW` with SynicTimerDxe on the stack, and ended in a triple fault at the same instruction.
- **The Azure Linux child under VT-x,** now `child-azurelinux`'s: with hv's release build, its firmware was still in DXE
  on two Xeon 6975P-C runners when OpenVMM's watchdog fired, at 121.6 s (lane run 50718447254), as stage A's is.
- **The rehearsal of the new default,** lane run 51261001543: the plain children asked for stage B by name, and all of
  them passed, on five AMD jobs and on a Xeon 6975P-C. There, `child-linux-hv1`'s child was up after 83 s with hv's dev
  build, and after 329 s with its release build. In stage A, in the same job, it took 337 s, and logged an RCU stall
  while it powered off.

`svm-child-linux`, `svm-child-linux-smp` and `svm-child-linux-hv1` are on the AMD jobs' image list, and so is
`svm-child-azurelinux-xapic` (#2918), whose UEFI firmware uses the xAPIC page, as no other child's on the lane does. In
its trial, lane run 51351790043, it passed with each of hv's builds on two EPYC 9V74 runners. On an EPYC 7763, its
firmware's stack overflowed with each of them, at 8 s, where `svm-child-azurelinux`'s didn't with the dev build. That's
the overflow above: in those two boots, too, the firmware ran slowly from its start. It needn't be the page's doing:
against older boots on EPYC 9V74 runners, the page shows no sign of slowing the firmware. So the scenario stays
non-blocking for #2108 as well. Its VT-x twin stays out as `child-azurelinux` does.

**Stage A keeps scenarios of its own,** whatever OpenVMM's default is (#2052): `child-linux-smp-stagea`,
`child-linux-hv1-stagea` with the HV#1 interface, and `child-azurelinux-stagea`, each with an SVM twin. One of
`child-linux-concurrent`'s three children runs in stage A too.
- The AMD jobs' image list has the three SVM twins. Only the Azure Linux child's is non-blocking (#2108).
- The Intel jobs' image list has `child-linux-smp-stagea`, non-blocking (#2715). An Intel job's scenarios take 321 of
  340 minutes at their timeouts, which leaves no room for the 25 minutes of `child-linux-hv1-stagea`, and
  `child-azurelinux-stagea` stays out as `child-azurelinux` does. A dispatch can name both.

#### The AMD jobs' QEMU

The lane's AMD jobs run QEMU 11.2.0-rc4, with its own edk2 build, which they build from QEMU's source release, as
`tools/versions.toml`'s `[kvm-lane-qemu]` pins it; the Intel jobs keep Ubuntu's. Ubuntu 26.04's QEMU, 10.2.1, has two
bugs in its AMD IOMMU that `svm-root-dma-isolation` trips ([testing](testing.md), "QEMU's AMD IOMMU"):
- it walks an entry that maps one of hv's 2 MiB pages as a 4 KiB page, so edu's copy can land in the wrong page
  without a fault; QEMU commit 786550e2d3 fixes it, in 10.2.4, 11.0.2, and 11.1. xtask refuses the scenario on a QEMU
  without the fix;
- it writes every event's address as 0, so hv's lines read `IO_PAGE_FAULT at 0x0`, which the scenario's checks
  accept; commit 4adfb431c0 fixes it from 11.2.0-rc0 on, and no earlier stable release has it (11.1.4, 11.0.5, and
  10.2.4 don't).

So only 11.2 has both. 11.2.0-rc4 differs from 11.2.0 only in its version, and 11.2.0's tarball wasn't out when it
was pinned: pin 11.2.0 once it is. 11.2 also dropped `edk2-i386-vars.fd`, the template of OVMF's variables that its
x86_64 edk2 still boots with (QEMU commit 403337f1e6), so the build takes 11.1.0's, which `[kvm-lane-qemu]` pins too,
as `tools/install-qemu.ps1` does for local runs. An AMD job builds the emulator alone (`x86_64-softmmu`, with KVM and
the user-mode network, without debug information or tools) from the pinned tarball, checked against its SHA-256
digest, and caches the build, keyed on the pins, the build's options, and the runner's Ubuntu release. A build takes
about 4 minutes, and the entry is about 21 MB compressed (280 MB unpacked). Unlike the cargo caches, a run on any
ref saves it: the lane doesn't run on pull requests, and a branch that dispatches it makes one entry per pin, which
spares its later runs the build. The runner's QEMU package still installs, for the libraries that the build links.

### The KVM EPT reproducer

`kvm-ept-repro.yml` runs a reproducer without hv of the stale nested EPT translations that `map-stress` meets on the
lane's runners whose KVM runs under Hyper-V ([testing](testing.md), "Stale translations in map-stress"), for a report
upstream (#2322). Each of its jobs names its runner's CPU and the hypervisor below it, as the lane's jobs do. On an
Intel runner, the job builds `tests/probes/kvm-stale-ept`'s KVM selftest in Ubuntu's `linux-source-<version>` for its
kernel's version, and runs it three ways: as it comes, with a second vCPU parked in L1 (`-p`), and with its EPT tables
in memory that KVM maps with 4 KiB pages (`-s anonymous`). Only a run whose final `Stale:` line counts no stale round
passes: a stale round, a run without that line (a bad argument or an assertion), and a skip (no VMX or EPT, or no
access to `/dev/kvm`) each fail the job. The job's summary gives each run's result and stale rounds, and its artifact
keeps the runs' output, the kernel log's lines on Hyper-V and KVM, and KVM's parameters. An AMD job, whose KVM nests
SVM, stops after naming its runner. The workflow runs on demand only, two jobs at a time and one run at a time, so
dispatch it when the lane isn't running:
`gh workflow run kvm-ept-repro.yml -f jobs=<4, 8, 12, 16 or 20> -f args='<more arguments>' -f trace=true`, where
`trace` also records the runner's KVM MMU, and KVM's flushes through Hyper-V, over two short runs.
