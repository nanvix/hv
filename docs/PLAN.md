# hv — verified type-1 hypervisor: full plan and handoff

| | |
|---|---|
| **Status** | Plan approved 2026-12-01. M0 started 2026-12-01; see §9.1 for per-todo status. |
| **Repository** | GitHub [`nanvix/hv`](https://github.com/nanvix/hv) (public). Work lands through small PRs (`CONTRIBUTING.md`) |
| **This document** | Self-contained: a new agent session can start from it without the original conversation. Commit it as `docs/PLAN.md` and keep it current. |
| **Version pins** | Verified online on 2026-12-01 (§7.2) |

**Contents:** 0 Start here · 1 Goal and scope · 2 Decisions · 3 Environment snapshot · 4 Architecture ·
5 Repository layout · 6 Verification strategy · 7 Toolchain and test environment · 8 Testing strategy ·
9 Milestones and todos · 10 Risks · 11 Open items and assumptions to verify · 12 References ·
Appendix A: SQL to load the todos

---

## 0. Start here

### 0.1 Suggested first prompt for a new session
> Read `docs/PLAN.md` (the hv plan) completely. Follow §0: confirm the open items in §11.1 with me, load the
> todos from Appendix A, then start milestone M0 with `repo-scaffold` and `dev-env-setup`.

Open the repository root as the new session's workspace; this file is already there as `docs/PLAN.md`.

### 0.2 One-time steps for the user
1. Enable the **Windows Hypervisor Platform** feature from an elevated prompt, then reboot:
   `DISM /online /Enable-Feature /FeatureName:HypervisorPlatform /All`.
   *Status 2026-12-01: functional.* `WHvGetCapability` reports the hypervisor present and
   `NestedVirtSupport=1`, even though `Win32_OptionalFeature` reports `HypervisorPlatform` as disabled
   (InstallState 2). Probe the API rather than the feature state.
2. Keep Docker Desktop on the Linux engine and allow privileged containers (the Azure Linux Image Customizer
   needs them). *Status 2026-12-01: works;* a privileged container can attach a loop device.
3. ~~Choose the GitHub owner, repository name, and visibility.~~ Done: public `nanvix/hv`.
4. Bare metal: no hv boots on the development laptop (decision 2026-12-01). Bare-metal work targets a dedicated
   test machine, which still needs to be provided. Before any bare-metal step there, confirm that booting a
   custom hypervisor is allowed (§3.3), and have any disk-encryption recovery key at hand. Physical runs are
   deferred to v2 (owner, 2026-12-18; §2.2), so no bare-metal step comes before then.

### 0.3 Session setup for the agent
1. Use the repository root as the session workspace. It already holds this file as `docs/PLAN.md`; run
   `git init` there as part of `repo-scaffold`.
2. Load the todos and their dependencies with the SQL in Appendix A.
3. Work in dependency order (§9.1). Ready at the start: `repo-scaffold` and `dev-env-setup`, which are
   independent. Run `nested-vmx-probe` as soon as its dependencies are done: it gates M2 and validates the whole
   test setup.
4. At the end of every session, update the status column in §9.1 and any changed decisions, so the next session
   can resume.

### 0.4 Ground rules
- The decisions in §2 are confirmed by the user. Don't change them without asking; log any change in §2.2 with
  a date.
- **Verified by default:** every hv component lands with its Verus proofs. No `assume` or `admit` on `main`.
  Every `external_body` and `assume_specification` gets an entry in `docs/TRUSTED.md`, and the output of
  `cargo xtask trust-report` must not grow without review.
- Spikes produce throwaway code plus a short findings doc. Fold their conclusions back into this plan.
- Pin every external version in one file, `tools/versions.toml` (§7.2).
- Linux-side artifacts build only inside the pinned Docker image. Everything else builds natively on Windows.
- Never commit disk images, ISOs, or other large binaries. They live under `target\` or a cache directory.
- **Bare metal** runs only on the dedicated test machine, never on the development laptop. Ask the owner before every
  firmware change or boot-order change there. hv's boots there need one standing approval per iteration, which the
  owner gives on that iteration's plan and image (2026-12-04, `docs/bare-metal.md`). Never mount the machine's
  internal disk read-write from the hv root. Physical runs are deferred to v2 (owner, 2026-12-18), and no iteration
  is authorized before then.
- There is no self-hosted CI runner (decision 2026-12-01). QEMU/WHPX scenarios run locally through
  `cargo xtask qemu`.

### 0.5 Definition of done (every todo)
- Builds for all affected targets; `clippy`, `rustfmt`, `verusfmt --check`, and actionlint (on the workflows and
  actions) are clean.
- Verus verification passes for every touched verified crate, within its rlimit budget.
- Tests and QEMU scenarios are added or updated, and they pass.
- Docs are updated: `docs/*`, `docs/TRUSTED.md`, and this plan.
- The work is committed and CI is green.

---

## 1. Goal and scope

Build **hv**, an x86-64 type-1 hypervisor that boots on bare metal via UEFI and under QEMU. It runs a privileged
**Azure Linux 4 root partition**, and the root creates and manages multiple **child partitions**: Linux first,
then Windows Server 2025. hv is written in Rust and verified with **Verus at maximal depth**: all of hv's logic
is proven, apart from a small, inventoried trusted base (assembly, hardware intrinsics, UEFI pre-boot glue, and
the hardware models themselves).

The architecture follows Hyper-V and Xen. hv is a small isolation kernel that owns CPU virtualization, memory
ownership, second-level address translation (EPT), the IOMMU (VT-d), and world switches between partitions. The
Azure Linux root owns all physical devices and runs device emulation in user space: a fork of **OpenVMM** with a
new `virt_hv` backend, one process per child partition. Child vCPUs are **dispatched by the root**, KVM-style: a
VMM thread asks hv to run a vCPU on its current CPU. Linux therefore provides scheduling, pinning, and
overcommit, and hv contains no scheduler.

What the requirements mean here:
- **Linux first:** the Azure Linux 4 root, then Linux children, before any Windows child.
- **Multi-core:** hv itself is SMP, the root runs on every CPU, and children can have several vCPUs.
- **Bare metal:** hv boots through UEFI on real Intel hardware (a dedicated test machine first, a server later) as
  well as under QEMU.

**Non-goals for now:** nested virtualization inside partitions, live migration, device drivers inside hv
(beyond console, IOMMU, and APIC), confidential partitions, and a Windows root partition.

---

## 2. Decisions

### 2.1 Confirmed decisions

| Area | Decision |
|---|---|
| System architecture | Hyper-V/Xen style: a privileged Linux root partition from day one owns all hardware and does the device emulation; hv is the small verified isolation core |
| Root OS | **Azure Linux 4** (GA 2026-11-17; kernel 6.18 LTS, systemd 258, dnf5, glibc 2.42). The stock kernel has `# CONFIG_RUST is not set`, so we rebuild it as **`kernel-hv`**: the same spec and version plus a config overlay (`CONFIG_RUST=y` and the drivers we need) and one small, upstream-bound patch, which ships from the `.hv1` release on (§4.3). hv's root components ship as RPMs; images are built with the **Azure Linux Image Customizer** |
| Root boot | `hvloader.efi` loads hv plus the Azure Linux `vmlinuz` and dracut initramfs, then calls ExitBootServices. hv takes over all CPUs and **boots the root kernel directly** through the Linux boot protocol, so the root has no UEFI runtime services. The root filesystem is on a disk |
| VMM | Fork of **OpenVMM** with a new `virt_hv` backend; one OpenVMM process per child |
| vCPU dispatch | **Root-dispatched**: a VMM thread issues the `DispatchVp` hypercall on its current CPU. Dedicated cores come from `isolcpus` and affinity, overcommit from the Linux scheduler. No scheduler inside hv |
| Management | Hypercall API + `/dev/hv` + `hvctl` from the start |
| CPU backend | Intel VT-x + VT-d first; AMD-V (SVM) + AMD-Vi later (M8) |
| Verification | Maximal (§6) |
| Windows guests | Windows Server 2025 first; Windows 11 (vTPM + Secure Boot) later |
| Dev host | **Windows 11 native** on the laptop: Rust, Verus, and QEMU for Windows, with the **WHPX accelerator exposing nested VT-x**. No WSL2 |
| Linux-side builds | `kernel-hv`, `hvdrv`, the root tools, OpenVMM, and all Linux images build in a **pinned Docker image based on Azure Linux 4** (`mcr.microsoft.com/azurelinux/core:4-<date>`), driven by `cargo xtask`. CI uses the same image |
| Bare metal | A **dedicated Intel test machine**, not the development laptop (decided 2026-12-01); later an Intel server with serial / IPMI SOL. Diagnostics still cover machines without a serial port: GOP framebuffer, memory log ring, persistent logs |
| CI | GitHub Actions hosted runners. Every PR: build, lint, Verus, unit tests, and the trust-report gate. Linux artifacts are built when `docker/`, `packaging/`, or `images/` change, and nightly. No self-hosted runner: QEMU/WHPX scenarios run locally through `cargo xtask qemu` |
| Repo / license | GitHub `nanvix/hv` (public); **MIT**, held by "The Maintainers of Nanvix". Every source file with comment syntax starts with the Nanvix two-line copyright header (`CONTRIBUTING.md`). `hvdrv` (the Linux kernel module) is "Dual MIT/GPL" so it can use GPL-only kernel symbols |
| Workflow | Autonomous (decided on the evening of 2026-12-01): PRs of about 400 changed lines (600 at most), one logical change each. GitHub Copilot reviews every ready PR; the author fixes or answers every review thread, resolves it, and labels the PR `ready-to-merge`; the orchestrator's merge captain merges it with a merge commit once the checks pass and every conversation is resolved. Stacked PRs open as drafts, and the merge captain marks one ready once it's at most 3 PRs above `main`, at most 8 per pass, which starts its CI (drafts skip CI) and its Copilot review; it merges after its parent, once its checks pass. The repository stays on GitHub Free, whose 20 concurrent Actions jobs CI and the Copilot reviews share (owner, 2026-12-02). Chains that the orchestrator links as native GitHub stacks merge through GitHub's stack merge (a trial since 2026-12-02). The owner decides design questions only. Conventions are in `CONTRIBUTING.md` |
| Branch protection | `main` requires the two checks of `ci.yml`: `checks` (trust-report, lint, build, test, and boot-smoke, as steps of one job) and `verify`; and resolved conversations. No required reviews; force pushes and deletion are blocked. Actions get a read-only default token, can't approve PRs, and must be pinned by SHA |
| Code layout | Verus specs and proofs live in separate files from executable code, per module: `foo.rs` (code + the contracts Verus needs inline), `foo/spec.rs`, `foo/proofs.rs`. Unit tests in `foo/tests.rs`, integration tests in `<crate>/tests/` |
| Architecture docs | `docs/architecture/`: a directory of pages with Mermaid diagrams, kept architectural and updated by the PRs that change the architecture |
| OpenVMM fork | The existing public fork `nanvix/openvmm`, with hv's work on `hv/...` branches; it's the `third_party/openvmm` submodule. `virt_hv`'s PRs go to the long-lived `hv/main`, from upstream OpenVMM 0f1f0f08, under the `hv-main` ruleset (a PR, resolved threads, merge commits only, Copilot review on push, no deletion or force push), and the orchestrator merges them. GitHub keeps the fork's Actions disabled, so `virt_hv`'s CI runs from nanvix/hv (`virt-hv.yml`, 2026-12-03). The spike's `virt_hv` skeleton stays on `hv/virt-hv-spike` as a reference, and `openvmm-virt-hv` (M5) lands it through reviewed PRs. Upstreaming `virt_hv` and proposing `CONFIG_RUST=y` to Azure Linux are decided later |
| Isolation theorems | **T1:** no frame is reachable by two children; child-to-child sharing is excluded, with no future support planned. **T10 (new):** a child reaches only frames it owns or `Shared(Root, itself)`. **T3** also allows the root-accessible firmware regions (ACPI tables, RMRRs), never `Hv` or `HvPool` frames. **T4:** after an unmap returns, no CPU or IOTLB can *use* a stale translation, and no CPU uses a cached translation under a reused EPT root or VPID before it has invalidated it (§6.2) |
| Device DMA (v0) | Child RAM stays in the root's VT-d identity domain, so root devices may DMA into child memory: children trust the root, and OpenVMM's backends can do zero-copy I/O. No device ever reaches `Hv` or `HvPool` frames |
| Platform lock bits | hv refuses to start while a chipset or firmware lock bit is open (a boot precondition of the global invariant). Under QEMU, if q35 leaves them open, hv needs an explicit, documented dev-only override |
| SMT | **Off by default:** only one hardware thread per core runs the root and children. hv starts each sibling once, to enable machine checks on it, then parks it in hv for good, as Linux does with `nosmt`. Enabling SMT is an explicit opt-in (`[hv] smt` in `hv.toml`, from `perf-hardening`): every thread then runs a root vCPU, and the root's Linux core scheduling isolates siblings, with a cookie of its own for each partition's VMM from `hvctl` (2026-12-02) |
| Root access to hv | `/dev/hv` is root-only, and each open file manages only the partitions it created. VMCALL from root user mode (CPL 3) gets #UD: only `hvdrv`, in the root kernel, calls hv |
| Root APIC | hv switches every LAPIC to **x2APIC** before it starts the root, presents it as locked so the root stays in x2APIC mode, and intercepts only the x2APIC ICR MSR (0x830). No xAPIC MMIO trapping. The root uses physical destination mode (`x2apic_phys`), because it has no interrupt remapping |
| Nested VMX | The M0 gate passed: **GO** for M2 (`docs/nested-probe.md`), with mandatory fallbacks under nesting (§7.5) |
| QEMU | **11.2.0-rc0** (installer `20261201`, plus the files it lacks, copied from 11.1.0) until the first complete 11.2 installer ships, then that one. 11.1.0 works only with `-cpu host,-vmx` (§7.2, §7.4) |
| Hypercall ABI | **TLFS-style** calling convention, and TLFS layouts for the exit messages and register names, so `virt_hv` reuses `virt_mshv`'s decoding. Call codes and semantics stay hv's own (§4.8). Tagged `abi-v0` on 2026-12-02: later changes are additive, or go into a later version |
| Verus pipeline | Plain cargo builds and tests, with the ghost code erased. The CI gate verifies each crate on its own (`cargo verus focus`), under that crate's rlimit budget (owner, 2026-12-02). vstd comes from crates.io (§6.5). Recommended by `verus-toolchain-spike` and implemented; reversible |

### 2.2 Decision log: alternatives considered

| Topic | Chosen | Considered and rejected | Notes |
|---|---|---|---|
| I/O architecture | Linux root partition from day one | Hybrid (verified core + minimal in-hv devices + a later service partition); pure static partitioning (Jailhouse/Bao); monolithic (ESXi) | The root is trusted by its children, like Xen's dom0 |
| Root boot | hv direct-boots the root after ExitBootServices | UEFI late launch (virtualize the running firmware, chain-load GRUB, root keeps UEFI runtime services) | Consequence: no efivars in the root; SMBIOS needs care |
| VMM | OpenVMM + `virt_hv` | Cloud Hypervisor backend; own VMM on rust-vmm crates; Microsoft Hypervisor ABI compatibility (run upstream `mshv_root` unmodified) | OpenVMM brings mu_msvm UEFI, VMBus devices, and Windows in-box drivers |
| vCPU scheduling | Root-dispatched | hv-scheduled dedicated cores, later an hv scheduler; both | Supersedes the user's earlier "pin first, scheduler later" answer |
| Management | API first | Boot-time manifest + serial shell first; manifest only | |
| Verification depth | Maximal | Verified core only; lightweight targeted proofs | |
| CPU backends | VT-x first, then SVM | VT-x only; both at once; SVM first | |
| Windows target | Server 2025 first | Windows 11 first; Server only | |
| Dev host | Windows-native QEMU/WHPX | WSL2 Ubuntu + KVM (first draft) | Changed on user feedback: QEMU runs natively on Windows |
| Linux builds | Docker container | CI-only artifacts; Docker plus CI cache | |
| Root OS | Azure Linux 4 | Generic LTS kernel + busybox/Buildroot initramfs (first draft) | Changed on user feedback |
| Repo location | A native Windows checkout | `~/src/hv` inside WSL2 | |
| CI | Hosted + self-hosted | Hosted only; local only | |
| License | MIT | MIT OR Apache-2.0; Apache-2.0 | |
| Bare metal (2026-12-01) | A dedicated test machine | The development laptop first | Owner decision at kickoff (§3.3) |
| Repository (2026-12-01) | Public `nanvix/hv` | A private personal repository | Owner decision; public repos also get free hosted CI minutes |
| CI runners (2026-12-01) | Hosted only; Linux artifacts when their inputs change, and nightly | A self-hosted Windows runner on the laptop; Linux artifacts on every PR | QEMU/WHPX scenarios run locally |
| PR workflow (2026-12-01) | PRs of about 200 lines; the owner merges them with merge commits | An `approved` label with the orchestrator merging; squash or rebase merges; a bot account for formal approvals; 400- or 600-line PRs | GitHub doesn't let an author approve their own PR, and the agents open PRs under the owner's account |
| Verus bumps (2026-12-01) | Weekly, through a dedicated PR | Monthly; quarterly; on demand | The pin stays at the release `0.2026.11.29.f823b28`, not the rolling pre-release |
| OpenVMM fork (2026-12-01) | The existing `nanvix/openvmm`, with `hv/...` branches | A private mirror; a separate public mirror | |
| Proof/test layout (2026-12-01) | Per module (`foo/spec.rs`, `foo/proofs.rs`, `foo/tests.rs`) | Crate-level mirror trees | Child modules can see their parent's private items |
| Architecture docs (2026-12-01) | The `docs/architecture/` directory | A single `docs/architecture.md` | Owner request |
| Stacked PRs (2026-12-01) | Drafts until the PR below them merges; the orchestrator's watcher then marks them ready | Stacked PRs opened ready for review | Only ready PRs are in the owner's queue |
| Pre-review (2026-12-01) | An automated pre-review comment on every ready PR | Owner review only | Authors fix the findings and reply to the comment |
| PR size cap (2026-12-01) | Enforced from now on | Exceptions case by case | 9 earlier PRs over the cap were accepted as they were |
| Branch protection (2026-12-01) | Required checks, no required reviews, no force pushes or deletion; branches needn't be up to date | Required reviews; up-to-date branches before merging | The owner merges his own PRs, and stacked PRs merge in sequence |
| Actions hardening (2026-12-01) | Read-only default token; Actions can't approve PRs; SHA-pinned actions | Write tokens by default; tag-pinned actions | |
| actionlint (2026-12-03) | `cargo xtask lint`, and so CI's `checks`, runs actionlint over the workflows and the repository's own actions, pinned in `tools/versions.toml` (§0.5) | | It would have caught #945's invalid `fuzz.yml` before it merged (maint-tooling-2's question) |
| Copyright (2026-12-01) | "The Maintainers of Nanvix" in `LICENSE`, and the Nanvix two-line header on every source file with comment syntax | A personal copyright holder; no per-file headers | A sweep PR adds the headers to existing files and turns on a lint check. New `.rs` files in `nanvix/openvmm` get the same header |
| Isolation theorems (2026-12-01) | T1 without child-to-child sharing; the new T10; T3 with the root-accessible firmware regions; T4 on the *use* of stale translations, plus a tag-reuse rule | T1's "unless both explicitly share it" (the approved plan) | Child-to-child sharing has no planned future support |
| Root-device DMA (2026-12-01) | Allowed into child RAM in v0 | Child RAM outside the root's VT-d domain | Children trust the root; zero-copy I/O stays possible |
| Platform lock bits (2026-12-01) | hv refuses to start while one is open | Trusting firmware to set them | A dev-only override may be needed under QEMU |
| SMT (2026-12-01) | Off by default, with an explicit opt-in | Linux core scheduling of VP threads by default (the approved plan) | Stronger isolation than core scheduling. hv still starts each sibling once and parks it (#134): a broadcast machine check that finds CR4.MCE clear on any thread shuts the machine down |
| SMT opt-in (2026-12-02) | Deferred to `perf-hardening`: the `[hv] smt` key lands there, together with Linux core scheduling of the VP threads. Until then, hv always parks the siblings (§4.4) | Adding the key with `smp-bringup` | Core scheduling is what isolates siblings when SMT is on, so the key alone would let siblings run different partitions with nothing isolating them. `smp-bringup` is done with the default path |
| Root access to hv (2026-12-01) | `/dev/hv` root-only and scoped per open file; #UD for VMCALL from root CPL 3 | A `/dev/hv` handle that reaches every partition; hypercalls from root user mode | |
| Root APIC (2026-12-01) | x2APIC before the root, presented as locked; only the x2APIC ICR intercepted | Also trapping and decoding xAPIC MMIO (the approved plan's fallback) | Nested VMX offers no APIC virtualization, so trapping xAPIC MMIO would mean decoding every APIC-page access. The lock (#134) keeps Linux from switching back to xAPIC mode, which it would do without DMAR and with the hypervisor bit hidden |
| Nested-VMX gate (2026-12-01) | GO for M2, with mandatory fallbacks (§7.5) | A bare-metal Linux KVM runner (the planned fallback) | `docs/nested-probe.md` |
| QEMU pin (2026-12-01) | 11.2.0-rc0 with files from 11.1.0, until a complete 11.2 installer ships | Waiting for a complete 11.2 installer, with 11.1.0 and `-cpu host,-vmx` meanwhile; an MSYS2 build of master | 11.1.0 can't boot OVMF while CPUID shows VMX (§7.4) |
| Hypercall convention (2026-12-01) | TLFS style, with the TLFS exit-message and register layouts | An hv-specific convention and layouts | Still no Microsoft hypervisor ABI compatibility: call codes and semantics are hv's own |
| `virt_hv` skeleton (2026-12-01) | Stays on `hv/virt-hv-spike` as a reference; `openvmm-virt-hv` lands it through reviewed PRs | Merging the spike into `hv/main` | |
| `virt_hv` home and CI (2026-12-03, confirmed by the owner) | `virt_hv`'s PRs go to nanvix/openvmm's long-lived `hv/main` (upstream OpenVMM 0f1f0f08) under the `hv-main` ruleset, and the orchestrator merges them. GitHub keeps the fork's Actions disabled, so `virt_hv`'s CI runs from nanvix/hv: `virt-hv.yml`, a `workflow_dispatch` workflow that takes a nanvix/openvmm ref and runs without caches, so the fork's commits can't write hv's cache. `virt_hv` takes `libhv` as a Cargo git dependency on nanvix/hv, pinned by `rev`, with no copies | Re-enabling the fork's Actions and turning off the heavy upstream workflows (option A, the owner's call) | The orchestrator decided it while the owner was unavailable, and the owner confirmed it on 2026-12-03. Copilot's review runs in the fork, and the orchestrator also reviews the larger `virt_hv` code PRs |
| `virt_hv` guest memory in v0 (2026-12-03, confirmed by the owner) | `hvdrv` pins a snapshot of the pages, so `virt_hv` refuses device memory regions (`supports_device_memory` is false), and every VA invalidation or remap of a mapped range comes after `UNMAP_GPA`. Until `hvdrv` pins read-only ranges (the `/dev/hv` interface's option (c), #934), a read-only guest range is served from a copy, writable anonymous memory that the child maps read-only: the source stays immutable while it's mapped, each copied range is logged, and a tracked item replaces the copy | Dynamic regions through `UNMAP_GPA` hooks, or an MMU notifier in `hvdrv`, which would be an `hvdrv` design change for the owner | |
| Verus pipeline (2026-12-01) | Plain cargo, with `cargo verus verify` as the gate; per-crate rlimit metadata (default 10) | `cargo verus build` for every build; one global `--rlimit 60` | Recommended by `verus-toolchain-spike`; reversible |
| PR workflow (2026-12-01, evening) | Copilot reviews every ready PR; the author resolves every thread and labels it `ready-to-merge`; the merge captain merges with merge commits; PRs of about 400 lines (600 at most); stacked drafts marked ready by the merge captain at most 3 PRs above `main` (2026-12-02) | The owner reviewing every PR, after an automated pre-review comment; 200-line PRs | Supersedes the morning's PR workflow, stacked-PR, pre-review, and size-cap entries. The owner decides design questions only; `main` requires resolved conversations |
| Merge throughput (2026-12-02, owner) | Stay on GitHub Free, whose 20 concurrent Actions jobs CI and the Copilot reviews share. The merge captain still marks stacked drafts ready at most 3 PRs above `main`, and at most 8 per pass | A GitHub Team plan; a merge queue | From the owner's merge-throughput study: those 20 jobs are the bottleneck, and a merge queue would slow the draining of stacks by about 41% |
| Linked stacked PRs (2026-12-02, trial) | The orchestrator links some chains of stacked PRs as native GitHub stacks. The merge captain merges a stack's longest ready run, from its bottom, with GitHub's stack merge, which makes one merge commit for the run. The owner of a linked stack updates an upper layer by rebasing it onto the layer below, never by merging that layer in | | GitHub requires its stack merge for linked PRs. After a partial merge, GitHub rebases the layers above, which drops merge commits and would redo the conflicts resolved in them. Tried first on two stacks (#573, #574) |
| Child MONITOR/MWAIT (2026-12-01) | Hidden from the child's CPUID, and executing them raises #UD everywhere: nested VMX forces their exits, and hv forces them for every child elsewhere, against CVE-2022-27672 (#2399) | | Nested VMX forces MONITOR and MWAIT exiting (#142) |
| `libhv` toolchains (2026-12-01) | Rust 1.100.0 and OpenVMM's 1.97.1 (§7.3) | 1.100.0 only (the approved plan) | `virt_hv`, built with OpenVMM's toolchain, links it (#145) |
| Root INIT/SIPI (2026-12-01) | hv-level signals on every platform: hv parks APs and emulates INIT and SIPI from the ICR intercept (§4.2) | The verified wait-for-SIPI state machine where the CPU offers that state, parked APs otherwise (the approved plan) | One path everywhere; nested VMX needs parked APs anyway |
| hv-abi details (2026-12-01) | Verified code sees hv-abi through a dedicated `hv-abi-verus` crate, with its constants checked against hv-abi at compile time; TLFS status values; page-aligned input and output pages; one form (fast or memory) per call; hv picks the frames on withdraw; a root frame maps into a child at most once; atomic register get/set; `DispatchVp` reports its outcome in RDX | hv-abi's Verus spec inside `hv-spec` (§2.3) | All as `hv-abi-v0` recommended |
| Frame ownership (2026-12-01) | A table of 2 bytes per frame up to max(4 GiB, the end of the memory map), `Reserved` above; free frames on a fixed-capacity stack; children's metadata only from root deposits | | As `frame-ownership` recommended |
| hv-early details (2026-12-01) | Memory-unsafe intrinsics are `unsafe fn`; a `docs/TRUSTED.md` "hv wiring" category for unverified glue; `isa-debug-exit` only when CPUID reports a hypervisor, else a reset through port 0xcf9; test hooks as cargo features | | As `hv-early` recommended |
| Hardware models (2026-12-01) | Lemmas public in spec-only crates; hv refuses to start unless VT-d supports read and write draining and needs no write-buffer flush (RWBF = 0); a conservative DEBUGCTL mask (LBR, BTF, and since #2943 two freezes that Linux uses, where every CPU takes them) with guest writes trapped; unmodeled VMX controls stay off until needed; VM re-entry by a narrow trusted assumption plus executable checks where hv changes guest state; VM-exit conditions and INIT/SIPI register state modeled during `root-vmx` | | As `spec-model` (hwspec) recommended |
| Minor details (2026-12-01) | Boot: `BootInfo` carries the firmware's UEFI memory map unchanged, and verified hv code parses it; hv is a static higher-half executable at `0xffffffff80000000`; `hv.toml` defaults to `log = "info"`, `serial = "com1"`, and `reserve_mib = 256`, and unknown keys are errors; the entry identity map covers max(4 GiB, the end of RAM, the end of the framebuffer), and it also reaches the end of the highest range that the firmware's map lists below 128 TiB ([boot](architecture/boot.md)). hv-spec: pool frames record whose metadata they hold; one global EPT-generation counter; hypercalls fail as "invalid" exactly when their preconditions fail, and otherwise only for lack of memory | | All as recommended by the todos that raised them |
| ACPI, xtask, and CI details (2026-12-01) | ACPI: the RSDP's Length is ignored, as ACPICA does; a fixed-size list (the RSDT's and XSDT's addresses, a device scope's path) ignores a trailing partial record, while a list of variable-length entries (MADT, SRAT, DMAR) must exactly cover its region, so a partial entry fails; consumers check RMRR alignment; the FADT decodes only the fields hv uses; the fixture capture script stays in Python; fuzzing runs nightly in CI. xtask: a `[package.metadata.hv] target` marker; `fatfs` 0.3.6 for QEMU, and a pinned `fatfs` git revision before bare metal. CI: runs on `main` aren't cancelled; the runner is pinned to `ubuntu-26.04`; QEMU and OVMF come from Ubuntu, unpinned, with their versions printed | | All as recommended |
| Trusted base listing (2026-12-01) | `docs/TRUSTED.md` gets a "Library specifications" category, and hardware-model entries by module path; the trust report also lists `#[verifier::external]` items and external type specifications. Real-hardware fixtures are committed only after scrubbing, and raw dumps stay local | | All as recommended |
| Child #AC and #DB (2026-12-02) | Always intercepted for children and reflected back; the VMM can't turn them off (§4.6) | Leaving them to the VMM's exception policy | Without the intercept, a guest can hang the CPU in an exception-delivery loop with no exit (CVE-2015-5307, CVE-2015-8104); KVM intercepts both for the same reason |
| Partition deletion (2026-12-02, owner) | `DeletePartition` takes only an empty child, with no mapped guest pages and no VPs; `hvdrv` unmaps, deletes the VPs, deletes the partition, then withdraws (§4.8) | A deletion that unmaps and deletes the VPs itself | Every call does bounded work, and hv has no "deleting" state |
| Large child pages (2026-12-02, owner) | `MapGpaPages` has a large-page flag, as the TLFS's `HV_MAP_GPA_LARGE_PAGE`: each rep entry then maps one 2 MiB-aligned, physically contiguous root range to a 2 MiB-aligned GPA. Unmap and protect take it too, and a 4 KiB rep inside a large mapping fails (§4.5) | 4 KiB entries only | One call holds at most 509 page entries, so without the flag child RAM never got large pages. hv handles a large mapping whole, so it never splits one, and unmapping never needs memory |
| Root x2APIC destination mode (2026-12-02) | Physical: hv appends `x2apic_phys` to the root's command line, and every root CPU's x2APIC ID must be below 255 (§4.3) | Linux's default cluster mode | Without interrupt remapping, cluster mode programs MSIs and IOAPIC entries with only 8 destination bits, so device interrupts can't reach x2APIC IDs of 8 and up. Multicast IPIs cost one intercepted ICR write per destination CPU |
| TSC offset (2026-12-02, owner) | Writing any VP's TSC register sets the partition-wide TSC offset, as in Hyper-V: all VPs of a partition share one offset (§4.8) | The offset set only as a partition property during setup | |
| Verification gate (2026-12-02, owner) | CI verifies each crate on its own (`cargo verus focus`), under that crate's rlimit budget (§6.5) | One `cargo verus verify` run over the workspace, with one global `--rlimit` | In one run, verified dependencies get Verus's default rlimit instead of their own budget, and shared ones are verified again for each dependent (`docs/verification.md`) |
| Locking in v0 (2026-12-02, owner) | One lock serializes all partition and memory hypercalls (§4.5) | A mapping lock per partition (the approved plan), which comes later | |
| Root sleep (2026-12-02, owner) | Only S5 (poweroff) is allowed, and S3 and S4 are refused. Without an S5 value in the DSDT, hv refuses every sleep request (§4.3) | | Fails closed |
| `TranslateGva` in v0 (2026-12-02, owner) | Rejects the "set accessed/dirty bits" option with `INVALID_PARAMETER`; the verified walker only reads guest memory (§4.8) | Setting the bits, as an access would | `docs/abi.md` drops the option |
| Azure Linux images (2026-12-02, owner) | Accepted as built: `kernel-hv` packages with a `.hv` build ID, from the exact kernel source RPM, pinned; serial autologin plus an SSH key generated at build time, with no password; a 4 GiB root disk (§4.9, §7.3) | | As `azurelinux-images` built them |
| Exception-delivery loops (2026-12-02, owner) | After hv reflects an exception whose exit interrupted another event delivery (IDT-vectoring information valid), it returns the CPU to the root instead of re-entering the child. As defense in depth, it also returns to the root after 64 consecutive exits that it handled itself (§4.4) | Re-entering the child after every exit that hv handles | The forced #AC and #DB intercepts turn the CVE-2015-5307 and CVE-2015-8104 loops into exits, but without these rules hv would re-enter the child forever. With them, a child can never pin a physical CPU in hv, and the normal path costs nothing |
| ABI v0 (2026-12-02, owner) | Tagged `abi-v0`, with the remaining ABI choices accepted as implemented. Later changes are additive (calls, fields, and message types that feature bits announce) or go into a later version, and `docs/abi.md` says which (§4.8) | | |
| ABI additions after `abi-v0` (2026-12-02) | All additive: `DispatchVp` reports hv's bounded-time returns as `interrupted` (#555); discovery leaf `0x4000_0004` gives the most VPs that a partition can have, 256 in v0, and the width of a child's guest-physical addresses, 48 bits in v0 (#563); a new VP starts in the architectural power-up state (Intel SDM Vol. 3A, Table 10-1), and a register keeps its reset value until the VMM sets it or the VP runs (#576); a withdrawal never needs memory, so it never fails with `INSUFFICIENT_MEMORY` (#634); `GetVpState` with too small a buffer fails with `INSUFFICIENT_BUFFER` but still writes the state's size, and a call with no buffer pages is valid, so a VMM can ask for the size first, as with `WHvGetVirtualProcessorState` (§4.8) | | Orchestrator, minor; `docs/abi.md` has the details. A pool frame stays out of the root's mappings through the tables that its deposit split, so returning it allocates nothing. The state's size follows only from what the VMM configured, the VP's CPUID table |
| `DispatchVp` acceptance (2026-12-03, confirmed by the owner) | hv-spec stays VMX-free: `DispatchVp` enters a VP only if its registers and activity state are in `Platform::enterable`, the states that the platform's CPUs can enter under hv's controls, fixed at boot, and otherwise fails with `INVALID_REGISTER_VALUE`. hv-virt's `check` is exact (`ok == valid`). So that acceptance depends on the registers alone, the interrupt shadow is kept canonical, pending debug exceptions become a VP register (additive), and v0 refuses 32-bit PAE paging mode (§4.8) | Defining acceptance in hv-spec against hv-hwspec's VM-entry checks, which would tie the model to VMX's hidden VMCS fields and hv's controls; refusing PAE by a VP's history, which needs a per-VP model flag | The orchestrator decided it while the owner was unavailable, and the owner confirmed it on 2026-12-03, with the pending-debug register and the PAE refusal |
| ABI v0 clarifications (2026-12-03, confirmed by the owner) | A doc-only clarification that adds no status code and changes no layout or defined behavior stays v0 (#809, #813, #825, #837), and its PR says "ABI: v0, clarification only". A change to a layout, a status code, or a defined result goes to the orchestrator first (§4.8) | | v0 hasn't been released to any outside consumer, and this matches the rule for additive changes |
| T8 reset states (2026-12-03, confirmed by the owner) | hv-virt has a view-level `real_mode(g)` predicate: hv-vp proves it of `CreateVp`'s state and of INIT followed by SIPI, and hv-vmx's `lemma_real_mode_passes` turns it into `guest_state_ok`. `set_activity(WaitForSipi)` clears what INIT discards outside the view: the pending-debug bits that the new register doesn't hold (enabled breakpoint and RTM), and interruptibility bits 2 and 4. INIT resets the pending-debug-exceptions register itself, with its other registers. Composing these facts stays in hv's glue, under approved rows, and `docs/composition.md` lists it (§6.2) | A trait-level ghost `hidden()` now, which would verify the composition too | A later strengthening, offered to the owner only if T8 is wanted end to end |
| Frame table span (2026-12-02) | The 2-byte codes span max(4 GiB, the end of the memory map's last RAM or hv region); every frame above is `Reserved`, and MMIO that hv keeps above the span makes it refuse to start (§4.5) | The end of the map's last region of any kind (2026-12-01) | A high reserved region, AMD's HyperTransport hole near 1 TiB under QEMU TCG, made hv allocate 512 MiB of codes and panic at boot (#546). The table's view doesn't change |
| Pool capacity (2026-12-02) | 1/64 of the root's RAM frames by default, with an `hv.toml` key to override it (§4.5) | | As `frame-ownership` recommended; reversible |
| Real-hardware memory maps (2026-12-02) | `frame-ownership`'s host tests over a real machine's memory map wait for the bare-metal test machine (§8.1) | A stand-in from the development laptop | Under Hyper-V, Windows doesn't see the firmware's memory map, and the repository is public. As `frame-ownership` recommended |
| iTLB multihit (2026-12-02, owner) | Unless every CPU enumerates `PSCHANGE_MC_NO` (`IA32_ARCH_CAPABILITIES` bit 6; a CPU without that MSR, because CPUID.(7,0):EDX[29] = 0, doesn't) and supports 2-MByte EPT pages (`IA32_VMX_EPT_VPID_CAP` bit 16, #781), hv backs each child large mapping with one 4 KiB-level table of 512 entries, each with the mapping's own rights (executable only if the mapping is), instead of a 2 MiB EPT leaf; otherwise children get real 2 MiB leaves. The ABI doesn't change: the mapping is still one unit, a 4 KiB rep inside it still fails, and unmapping it frees the table without needing memory. Without 2 MiB leaves, a large map may take a third pool frame, for the table, so it fails with `INSUFFICIENT_MEMORY` in one more case. The root's own large EPT pages stay (§4.5) | KVM-style non-executable huge pages, split on execute faults; refusing large maps behind a new discovery bit; accepting the risk | On an affected CPU, a child that changes the size of a page it executes from, along with its address or memory type, can cause a machine check that hangs or shuts down the machine (CVE-2018-12207). With 4 KiB EPT entries, every TLB entry for child code is 4 KiB, so only TLB reach changes. A 2 MiB EPT leaf is a misconfiguration on a CPU without 2-MByte EPT pages, so the same tables serve there (#781). The root is trusted for availability, so its large pages are an accepted risk (`root-vmx`) |
| `hvdrv` build (2026-12-02, owner) | An out-of-tree Rust-for-Linux module built against `kernel-hv-devel` and packaged as `hvdrv-kmod`, with a small C file inside it that only wraps the kernel functions that are macros or inline in C. It includes `hv-abi` through `#[path]`, and `hvdrv` needs no change to `kernel-hv` (§7.3) | An in-tree build inside `kernel-hv`; `hvdrv` in C; a separate C module that exports helpers to a Rust `hvdrv` | As `r4l-module-spike` recommended (`docs/r4l-notes.md`): every gap in 6.18's kernel crate has a small workaround. An in-tree build rebuilds `kernel-hv` for every `hvdrv` change and carries a source patch, and a C `hvdrv` would mirror `hv-abi` in a header that can drift. If `kernel-hv-devel` stops carrying usable Rust artifacts, or `hvdrv` needs a kernel symbol that isn't exported to modules, the build goes back to the owner |
| Module signing (2026-12-02, owner) | `hvdrv` stays unsigned for now. A later todo signs `hvdrv-kmod` together with `kernel-hv`, before any bare-metal boot with Secure Boot (§7.3) | | `kernel-hv` signs its own modules with a key that its build generates and no package ships. Without Secure Boot, which QEMU and the test machine don't use, an unsigned module loads with a taint; with it, the kernel's lockdown refuses one, but hv boots the root without UEFI, so no lockdown applies under hv (`docs/r4l-notes.md`) |
| `/dev/hv` interface (2026-12-02, owner) | One open file per VMM, which names its partitions by hv's IDs. Typed ioctls cover whatever owns kernel resources or root frames: partitions, `MAP_GPA` and `UNMAP_GPA` (in bytes; no protect or query ioctls), VPs and their `mmap`ed run pages, `RUN_VP`, VP state, and `GET_INFO`. `MAP_GPA` pins for writing, except that it pins a range that the child gets without write rights for reading alone, if the VMM could make that memory writable itself: private anonymous memory, or a shared memfd or shmem mapping with `VM_MAYWRITE` that isn't sealed. It refuses any other range without write rights, and it checks and pins each batch under one hold of the mmap lock (`pin_user_pages` with `FOLL_LONGTERM`; owner, 2026-12-03, #934's option (c)). One allowlisted `HVCALL` pass-through, encoded with `hv-abi`, carries the value-only calls, such as properties, registers, the CPUID/MSR policy, `AssertInterrupt`, `LogRead`, and `Stats`. `RUN_VP` returns `EINTR` on a signal; an ioctl that makes hypercalls reports in its argument the exact `HV_STATUS` of the one that failed, except `DELETE_PARTITION`, whose teardown can finish after the ioctl returns; and the ioctl type is `0xB9` (§4.9, `docs/hvdrv.md`) | Typed ioctls for every call (KVM style, about 22); a descriptor per partition or VP; always pinning for writing, with `virt_hv` serving read-only ranges from a copy (until 2026-12-03); pinning any range for reading alone | No root frame ever comes from user space: hv validates every value that `HVCALL` passes, and `hvdrv` checks that the partition is the file's. Descriptors per partition or VP would need an anonymous-inode abstraction, which 6.18's kernel crate lacks. Read-only pins keep the guarantee that a child never writes memory that its VMM couldn't, and `hvdrv-module` checked that 6.18 supports them |
| Child world switch (2026-12-02, owner) | IBPB on both directions of every dispatch, root to child and child to root. In v0, children don't see AMX/XFD, PKS, CET (shadow stacks and IBT), WAITPKG, Intel PT, LBR, or the PMU, so hv switches none of their state, and hv owns CR0.CD/NW and the CR4 enables of KL, CET, PKS, UINTR, and FRED for children (#646), so no child can turn them on. The root keeps its own VPID, and under VMX each child's VP has one of its own since `perf-hardening` (owner, 2026-12-18, #2398; v0 gave all children one): a dispatch flushes the VP's VPID on its CPU unless the VP last ran there and, since then, hasn't had its registers or state set by a call, and a VP that is deleted and created again counts as new (§4.4) | Fewer barriers, on the argument that the root is already in every child's TCB; a VPID per VP in v0 (`perf-hardening` gave one); no VPID for children | IBPB is defense in depth: enhanced IBRS doesn't separate guests, and the root is a guest too. Partitions stay isolated by the EPT-root (EP4TA) tag on every cached guest-physical and combined mapping, and an EPT root is reused only after the retire protocol has invalidated it on every CPU (T4), so a flush-rule bug could only confuse one partition's VPs |
| Child CR0 writes with PG (2026-12-03, confirmed by the owner) | hv owns a child's CR0.PG, as it does the root's: every MOV to CR0 that changes PG exits, and hv emulates the whole write as it does the root's, CR0, EFER.LMA with the IA-32e-mode entry control, and a flush of the VP's translations, with no message to the VMM and no v0 limitation (§4.4) | A new ABI message that hands the write to the VMM; refusing such writes as a v0 limitation; leaving PG to the hardware and emulating only writes that change PG together with CD, NW, or NE | It matches hv-spec, where hv handles every CR access. Owning PG let `child-linux-smp` pass: its AP's switch into IA-32e mode now goes through hv's emulation (world-switch, #1025's line) |
| Root IOAPIC without interrupt remapping (2026-12-02, owner) | `kernel-hv` carries one small, upstream-bound source patch: a locked x2APIC without interrupt remapping falls back to physical mode with APIC IDs ≤ 255. `linux-direct-boot` writes it in `git format-patch` form under `packaging/rpm/kernel-hv/`, it's rebased on each pinned-kernel bump, and the owner submits it upstream. Tests booted the root with `noapic` until it shipped, in `kernel-hv`'s `.hv1` release (#695, #697); the root now boots without it, with its IOAPIC in use (§4.3, §7.3) | Showing the root a recognized hypervisor; a virtual interrupt-remapping unit for the root (possible later); permanent `noapic` | Linux 6.18 crashes in `setup_IO_APIC` on hv's root: its x2APIC-without-remapping path runs only under a recognized hypervisor, and hv hides the hypervisor bit. A recognized hypervisor would break the root's bare-metal behavior, a virtual remapping unit is large, and `noapic` loses the IOAPIC pins above 15, such as GPIO and I2C devices. This one patch relaxes the rule that `kernel-hv` is only a configuration change |
| Trusted-base approvals (2026-12-02, owner) | The owner delegates routine `docs/TRUSTED.md` additions to the orchestrator, who approves each explicitly: assembly, thin hardware-access wrappers, wiring that only connects verified components, boot glue and the linker layout, external type specifications for plain data, and test-only items. Novel additions still go to the owner: new axioms or library specifications, new or changed hardware models, and trusted code that makes an isolation or security decision by itself. A widened entry is judged by what it adds: routine if the added trust falls in a routine category, the owner's if it adds a new kind of assumption (orchestrator clarification). A PR's "Trusted base" section records the approval, and the owner gets a daily digest of the rows added on `main` (§6.4) | The owner approving every addition | Entries widen as hv's glue grows |
| Hardware models (2026-12-02, owner) | Approved as trusted (`hv-hwspec`): paging, EPT, memory types, VT-d, the TLB and IOTLB, with their bit, address, and table helpers; the VMX capabilities, controls, host and guest state, entry checks, exits, and exit information; control-register and MSR accesses; the APIC; and registers. Then INIT/SIPI state, 32-bit and PAE paging, protection keys, linear addresses, and instruction fetch. Three corrections to the APIC model: an x2APIC ICR write ignores bit 12 instead of raising #GP; with interrupt or NMI exiting, STI or MOV SS blocking may leave an IPI pending instead of causing an exit at once; and with external-interrupt exiting, a fixed IPI's exit may wait until the processor priority lets the local APIC dispatch it, while NMI, INIT, and SIPI are unchanged (§6.2, §6.3) | | T8 relies on one assumption: the entry-check model is sound in one direction, so a state that passes its checks passes the processor's. The SDM removes the delivery-status bit in x2APIC mode, and KVM ignores it too; the weaker pending-IPI models make proofs over them hold on more CPUs. Accepted caveats: no real-CPU probe yet (a probe child once children run), and the differential reference model has the same author as the paging models |
| vLAPIC hardware models (2026-12-03, owner) | Approved as written (`hv-hwspec`): how a local APIC handles fixed interrupts (`lapic`), its register interface and what its registers read and do (`lapic::access`), IPI destinations in either mode, where a reserved delivery mode delivers nothing (`lapic::ipi`), power-up, INIT, and mode transitions (`lapic::mode`), and the timer's TSC-deadline mode (`lapic::timer`), with its one-shot and periodic modes since 2026-12-23 (#2949) (§6.1, §9.4 `vlapic-hv`) | | Each PR's model text as written (#827, #832, #836, #878, #897, #933). The vLAPIC's own choices where the SDM is silent, such as dropping a fixed interrupt to a software-disabled APIC and sending a lowest-priority interrupt to the lowest-index addressed VP that's software-enabled, or else to the lowest-index addressed one, are the orchestrator's (2026-12-03) |
| T4's assembly (2026-12-03, confirmed by the owner) | In hv-partition, from hv-ept's facts about its tables' memories, hv-partition's coverage invariant, and the CPUs' shootdown state that hv-shootdown's verified protocol gives through a port contract. hv-hypercall states T4 from hv-partition's one exported fact, and no trusted assumption is added. Walks during table edits are proven against hv-hwspec's TLB model, which reads each level at its own moment (§4.5) | hv-hypercall as the home; accepting a written argument for walks during edits (#798, #811) | paging-ept-2, partition-memory-2, and hypercall-dispatch-2 agreed on the home. The existing TLB model covers walk timing, so nothing waits for the owner |
| End-to-end obligation (2026-12-03) | hv-spec states it: hv's execution from a model initial state is a run of the model's steps, which gives T1–T5 and T10 in every state that hv reaches (#919). `docs/composition.md` argues the composition path by path, and the wiring stays trusted (§6.3) | Proving the composition in v0 | The coverage audit (#876) named composition as the gap |
| Partition-table capacity (2026-12-02) | 256 partitions by default, with an `hv.toml` key to raise it up to `hv-mm`'s limit of 16,384 (§4.5) | | Each slot costs boot-pool memory and shootdown state; reversible |
| Partition cap and freed memory (2026-12-02, owner) | When the partition table is full, `CreatePartition` fails with `NO_RESOURCES`, never `INSUFFICIENT_MEMORY`, so hv's answer never asks for a deposit; discovery also reports the cap, so tools can refuse early and show it. The root counts toward the cap, so there are at most cap − 1 children, and `hvdrv` maps the status to `ENOSPC`. Every frame that returns to hv's pool, from `DeleteVp`, `DeletePartition`, pruned tables, or anything else that hv frees, is zeroed before hv reuses it or the root withdraws it, so withdrawn pages are zero (§4.5, §4.8) | The status alone, or the discovery value alone; zeroing only a deleted VP's pages, or not scrubbing at all because the root is trusted | Answering a full table with `INSUFFICIENT_MEMORY` made `hvdrv` deposit until hv's pool was full; `hvdrv` also gives up after 4 deposits in a row that don't let a call progress (#723). The status changes `CreatePartition`'s verified contract in `hv-spec`: a full table is an invalid call that changes nothing. As `hv-abi-v0` asked |
| `hvctl stats` in v0 (2026-12-02) | hv-wide counters only. A partition's own counters stay readable only through its VMM's `/dev/hv` file, under the one-file-per-VMM rule (§4.9) | | VMM-served stats, or a read-only `STATS` for any opener, can come later if operators need them. As `libhv-hvctl` recommended; reversible |
| Physical NMIs (2026-12-02) | hv owns them, because its kicks are NMIs: every guest that hv enters, the root and children alike, runs with NMI exiting and virtual NMIs, and capability discovery refuses a CPU without virtual NMIs. The window from a per-CPU gate check to VM entry is a restartable sequence that hv's NMI handler rewinds, so a kick that hv acknowledges in host mode just before an entry can't be lost (§4.3) | Closing that window with the VMX-preemption timer, which nested VMX lacks, or with interrupt-window exits, which never fire for an AP in `cli; hlt` | Orchestrator ruling from the review of #572 and #575. NMI-window exiting stays an optional optimization. The window is trusted assembly with a `docs/TRUSTED.md` entry, and its protocol is verified abstractly; Linux and Xen use the same pattern |
| The root's CR0.PE and CR0.PG (2026-12-02) | hv owns them on every machine: only a MOV to CR0 that toggles one of them, or an LMSW that sets PE, exits, and hv applies it as the processor would, with the IA-32e-mode entry control following EFER.LMA. A switch to legacy PAE paging resets the platform (§4.3) | Owning them only under nesting; leaving CR0 to the hardware | Under WHPX, a root AP's `mov cr0` that sets PG with EFER.LME set kills the VP at L0 unless hv intercepts it. One KVM-style path serves bare metal and nesting, and with it the SMP root payload passes under WHPX (509 tests, 4 PKU skips). Orchestrator ruling on #684 and #685 |
| Nested HLT activity state (2026-12-02) | hv resumes a halted vCPU in the HLT activity state only when no hypervisor runs below it (CPUID.1:ECX[31] clear). Under nesting, a halted root vCPU re-enters active past its HLT, and the root's idle loop spins through HLT exits (§4.3, §7.5) | Resuming in that state wherever `IA32_VMX_MISC` bit 6 advertises it (the 2026-12-01 fallback); probing each CPU at VMXON | WHPX fails every VM entry in that state as invalid guest state (exit reason 0x80000021). A probe would rely on a failed entry being harmless and would need a scratch VMCS on every CPU. Only development and test runs spin, and bare metal keeps the HLT state (#614) |
| Root PAUSE exits under nesting (2026-12-03; KVM, 2026-12-06) | When CPUID reports a hypervisor, the root runs with plain PAUSE exiting, since WHPX offers no PAUSE-loop exiting: an interrupt reaches a running root vCPU only at its next exit to hv, and Linux's busy loops spin on PAUSE (§4.3, §7.5). Under KVM (CPUID 4000_0000H's "KVMKVMKVM"), which delivers such an interrupt at once, it doesn't, and a hypervisor that hv doesn't know keeps it (orchestrator, 2026-12-06, on the KVM lane's trial) | An NMI kick after hv forwards a root IPI (#834, closed as superseded), which doesn't help a polling CPU; making the root exit on external interrupts under nesting, with hv injecting them | With `idle=poll`, `root-azurelinux` passed 15 of 15 runs with PAUSE exits and stalled in all 8 without them. The root's interrupt model is unchanged |
| The root's TPR writes under nested SVM (2026-12-08, orchestrator, provisionally, pending the owner) | Under SVM and a hypervisor other than KVM (the PAUSE row's test), hv makes the root's x2APIC TPR writes for it on the same CPU; the root's other x2APIC accesses stay native, except the ICR's writes, which hv emulates, and its TPR writes stay native on bare metal and under KVM. WHPX's nested SVM never completes the root's own TPR write, which Linux makes as each CPU starts (#2129) | Intercepting every x2APIC write but the ICR's, which costs an exit for each EOI; intercepting none, which leaves a Linux root under SVM stalled under WHPX | One exit per CPU start. A departure, under nesting only, from the owner's rule that hv intercepts only the ICR (2026-12-01). Under WHPX only, the root's native TPR reads don't see hv's writes; Linux reads its TPR only to write it |
| Table-backed large mappings (2026-12-02) | Protect and unmap rewrite the 512 entries one at a time. While a protect that widens rights runs, a child's EPT violation can therefore be spurious: hv's child exit path re-checks the current EPT and resumes the VP when it now allows the access, instead of reporting the violation to the VMM (§4.5) | An atomic swap to a new table | A swap would need a pool frame, and protect can't fail. Every translation is the old one or the new one, so T4 holds after the final invalidation. As `ept-manager` recommended on #578 |
| Root security policies (2026-12-02, owner) | MSRs are default-deny: a root access to an MSR outside hv's reviewed table (about 70 ranges) gets #GP. A root triple fault, or a root EPT violation (an access to hv's frames or the IOMMU's registers), resets the platform. A root write that changes `IA32_MISC_ENABLE` bit 18, 22, or 34 gets #GP, and the other bits pass through. The root's XSAVE allowlist stays XCR0 `0x602E7` (x87, SSE, AVX, AVX-512, PKRU, AMX) and `IA32_XSS` `0x11800` (CET user and supervisor, HWP). ENCLS stayed untrapped in v0, since SGX is hidden from the root (§4.3), until `perf-hardening` trapped it with #UD wherever the processor allows ENCLS exiting (#2400) | Native access to unlisted MSRs, with a denylist of the risky ones (the "minimal intercepts" reading of §4.3); injecting a fault, so that the root might recover; letting the root change those bits; a smaller allowlist; trapping ENCLS with #UD now | Some MSRs take addresses that EPT doesn't confine, such as Processor Trace's output, the PEBS debug-store area, and the hardware-feedback pointer: through them, the root could make the CPU write hv's or a child's memory. New CPUs keep adding such MSRs, so a denylist would leave each new one open until someone listed it, and Linux tolerates #GP on MSR accesses. A working root never triple-faults or touches those regions, and children depend on the root anyway. Bits 18 (MONITOR/MWAIT) and 22 (the CPUID maximum-leaf limit) change the CPUID results that hv reads, and bit 34 would turn off no-execute paging for hv too. ENCLS exiting with #UD, already in the hardware model, came with `perf-hardening` (#2400). As `root-vmx` recommended |
| VT-d and ACPI (2026-12-02, owner) | The VT-d hardware models in `hv-iommu` (`caps::spec`, `regs::spec`, and `descriptor::spec`, with their extensions) are approved. On bare metal, hv refuses to start without a catch-all VT-d unit (`INCLUDE_PCI_ALL`); a development-only `hv.toml` override, off by default and documented as unsafe, covers QEMU. The IOMMU cache proof holds after every individual table write: in every intermediate state, whatever a unit may walk or cache maps only frames that the root's devices may reach at that point. hv collects run-time DMA faults whenever the root asks for stats or reads the log. An invalid firmware ACPI table, DSDT, or FACS stops the boot in v0 (§4.2, §9.4) | Holding the models for review; starting with a warning when no unit is a catch-all; a cache proof per whole hide or reveal that relies on the paging code's write order (the recommendation); collecting faults after each IOTLB drain, or only at boot; leaving a bad table out of the root's view and booting on | Devices that no unit covers do DMA untranslated, so they could reach hv's memory; QEMU's DMAR lists its devices explicitly. The models are checked by review against the VT-d specification, by host tests, and by QEMU runs under TCG and WHPX, with no real-hardware run yet. Until this decision, hv read DMA faults only at the end of boot. The strict ACPI rule is revisited if real firmware trips it during bare-metal bring-up |
| Machine checks (2026-12-03, confirmed by the owner) | Option A: the root keeps handling its own machine checks; a child's exits to hv, whose child exception bitmap includes #MC; and a machine check in hv or in a child makes hv log the MCA registers, save the persistent log, show the panic screen, and reset (§9.4 `crash-diagnostics`) | Option C, classifying machine checks and forwarding them, which is revisited on the bare-metal machine | The orchestrator decided it while the owner was unavailable, and the owner confirmed it on 2026-12-03 |
| Software watchdog (2026-12-03, confirmed by the owner) | No PMU, which nested WHPX doesn't offer. A CPU that has been in hv for more than 2 s gets an NMI kick that makes it report where it is, and hv stops if it isn't stopping 100 ms later. Under a hypervisor, both limits are five times longer, 10 s and 500 ms, since the host may deschedule a vCPU while it's in hv (§9.4 `crash-diagnostics`) | A PMU-driven NMI watchdog | Its trusted row is notable, since the watchdog can stop hv (#906) |
| VT-d takeover (2026-12-03, confirmed by the owner) | When firmware's invalidation queue won't stop, hv's takeover times out and hv refuses to start, with a clear log line (§9.4 `vtd-iommu`) | hv writing its own wait descriptor into firmware's queue, which is trusted code writing firmware memory | In QEMU, a unit turns its queue off only if the last descriptor that it fetched was a wait. Revisited on the test machine, and the bare-metal bring-up steps note it |
| Sleep escapes (2026-12-03, confirmed by the owner) | hv refuses to start when the root could sleep without passing through its PM1 control policy: a hardware-reduced platform's sleep control register, in any address space, or another platform's, unless it's the first or second byte of PM1a's control register, where the policy polices it too (#3046); or a PM1 control block outside I/O space. It also refuses a PM1 control block for which the FADT's older and newer field name different registers (#3046). Firmware's S4BIOS request is policed: a write to `SMI_CMD` whose byte equals `S4BIOS_REQ` is dropped, at any width, string I/O to that port gets #GP, and other SMI commands pass. Each refusal logs a clear line, and T3's intercept predicate covers them (§4.3) | Refusing to start whenever the FACS sets `S4BIOS_F` | Without these, the root could enter S3 or S4 and resume without hv. Consistent with the strict ACPI rule and the VT-d refusal, and revisited on the test machine (`root-vmx`, #608) |
| Root MTRR writes (2026-12-02) | A root MTRR write takes effect through two acknowledged invalidations of the root: hv splits the large pages that the new types cut, keeping their types, invalidates the root, changes the types, and invalidates the root again. The root's MTRRs are one shadow for the whole root (§4.3) | One rendezvous of all CPUs, followed by INVEPT (the approved plan) | The acknowledged invalidation needs no new SMP primitive, and Linux writes MTRRs rarely, inside its own rendezvous. Splitting first means that no CPU ever holds a large translation and a smaller one of another memory type for the same frame. As `hypercall-core` and `root-vmx` proposed (#558) |
| World-switch glue (2026-12-02, owner) | Two trusted rows approved as notable: hv's `DispatchVp` glue (#774) with the `hv_vp::child::Host` contract that the proofs assume, whose `enter` and `leave` switch XCR0, a child's XSAVE components, and the switched MSRs with XSAVEC and XRSTOR and a per-CPU root area, with IBPB both ways, and whose refused `prepare` changes nothing; and hv's VP directory glue (#729), whose `take` hands verified code typed, exclusive permissions for fresh pool frames (§6.4) | | Trusted code that the proofs rely on for isolation goes to the owner (§6.4) |
| Boot order (2026-12-02) | Frame table → VT-d → the root's identity EPT → the root kernel's load, then hv's own page tables. Only what VT-d's bring-up needs comes before it (§4.2) | Building the root's EPT and loading its kernel before VT-d comes up | No later boot step turns root RAM into hv's frames, so VT-d's identity domain stays right; at run time, a deposit hides each page from the domain itself. Agreed among `hv-early`, `vtd-iommu`, `root-vmx`, and `linux-direct-boot` |
| Frame census (2026-12-03, confirmed by the owner) | `Stats` gains a root-only `FRAMES` scope, an additive ABI change: `FrameStats` counts the frames of each class (`frames`, `hv`, `root`, `shared`, `pool_free`, `pool_used`, `reserved`) from verified counters that each operation keeps in constant time, which `hv-mm` proves sum to `frames`. A frame that a destroyed child left shared with the root shows in `shared`, and `hvctl stats --frames` prints the census (§4.8) | Scanning the frame table on each call, which a looping root could use to stall maps, unmaps, and dispatches; the pool's counters alone | For `child-tests`' `lifecycle-churn`, whose pool counters showed only metadata (#1037, #1054, #1056, #1064). Root-only exposure is fine, since v0's root is trusted with children's data |
| Hyper-V enlightenments (2026-12-03) | Two steps (§9.4 `hyperv-enlightenments`). Step 1 forwards the interface to OpenVMM's `hv1` emulator: a child's VMCALL exits with `HYPERCALL_INTERCEPT` and completes through the register page, the overlay pages are written in place in the child's RAM, and hv tells its own calls from TLFS hypercalls by their caller, the root kernel or a child. Step 1 doesn't advertise the paravirtual remote TLB flush and IPI hypercalls, so guests flush their TLBs and send IPIs as on hardware, and step 2 adds them as verified fast paths in hv (owner). Each fast path is opted into per partition, at setup, and the synthetic MSRs of the fast paths stay out of a new child's default MSR policy (owner) | A new call that only invalidates a VP's translations, for a slow path in step 1; inferring the opt-in from the VMM's hypervisor leaves; one switch for every fast path; overlays that hide the RAM under them | The orchestrator settled the first three as clarifications of the ABI; the owner decided the last two (`docs/architecture/enlightenments.md`) |
| SVM backend (2026-12-03 and 2026-12-04, owner) | The SVM backend does without next-RIP saving, decode assists, flush-by-ASID, and virtual NMIs, which QEMU's TCG lacks, so CI runs the SVM scenarios under TCG, and a manual run on AMD hardware checks TLB behavior. M8 starts on the AMD development host, in parallel with the DispatchVp chain rather than after `child-tests`, staffed from idle lines (2026-12-04; §7.6, §9.4 `svm-backend`) | Requiring those features, so that the SVM scenarios run only on AMD hardware; waiting for `child-tests` before M8 | `svm-backend`'s probe showed that TCG runs nested SVM with nested paging, without those four features (#1059, #1060). The design is `docs/architecture/svm-backend.md` (#1329) |
| SVM scenarios with children (2026-12-05, orchestrator, provisionally) | QEMU's TCG lacks XSAVEC and XSAVES, without which hv runs no child through DispatchVp, so CI runs the SVM scenarios through `svm-child-smoke`, whose test child switches no XSAVE state; the scenarios that run children through DispatchVp, through `child-linux`, run under nested SVM on the AMD development host's WHPX, with their results recorded (§7.6, §9.4 `svm-backend`) | Switching a child's XSAVE state in the standard format where a CPU lacks XSAVEC and XSAVES, so that TCG can run children | The ABI's VP state and hv-spec's XSAVE model carry the compacted area, so that fallback would make the ABI's bytes depend on the platform and drop the IA32_XSS switch, for a gain in CI alone |
| SVM hardware models (2026-12-05, orchestrator, provisionally) | While the owner is away, the SVM and AMD-only hardware models merge in stack order under the orchestrator's approval, logged for the owner: each once two lines other than its author have checked every claim that it puts to the owner against AMD's APM, or AMD-Vi's against AMD's IOMMU specification, and its author has fixed or answered each finding. #1472, which changes a model that VMX code uses too, stays with the owner; #1540 changed one too, until AMD's TOP_MEM2 default moved into an SVM-only model, `svm::mtrr`, which takes this route (2026-12-06) (§9.4 `svm-backend`) | Waiting for the owner | M8 is the critical path, and its code stacks on the models |
| NPT and the SVM gate (2026-12-04) | NPT reuses `hv-ept` through a nested-format trait in `hv-paging`, with EPT and NPT as its instances and `hv-ept`'s managers generic over it. hv's PAT gains WC and WP in entries 4 and 5, which NPT's leaves need for the root's MTRR types, while hv's own mappings keep using only entries 0 and 3. No guest but hv's own test guests runs under SVM, neither the root nor a child, until hv's speculation mitigations for AMD land (§9.4 `svm-backend`) | A separate NPT manager, a copy of about 5,000 verified lines; running the root under SVM before those mitigations | The orchestrator decided them; `docs/architecture/svm-backend.md` has the details (#1343, #1344) |
| Development host without VT-x (2026-12-03, confirmed by the owner; updated 2026-12-06) | Since the 2026-12-03 resume, development runs on an AMD host without VT-x: its WHPX gives QEMU guests nested SVM but not VMX, and TCG doesn't emulate VMX. From 2026-12-04, an Intel host with nested VT-x under WHPX, which the owner provided, ran hv's VT-x scenarios, such as the child runs, the integration and root-payload runs, `child-tests`' scenarios, benchmarks, and `virt_hv`'s end-to-end runs, in a separate agent session there, and §9.1's rows give the results. The owner stopped it on 2026-12-05 at 15:40 UTC, and it runs VT-x scenarios again since 2026-12-20, nested under WHPX, with §9.1's header giving the results. Since 2026-12-05, a PR records the VT-x runs that it owes, and no PR waits for one. Since 2026-12-06, CI's KVM lane runs them on hosted Intel runners under nested KVM (§7.6): the scenarios that need no Linux image now, and the Linux children with its phase 2. Proofs, tests, lint, fuzzing, image builds, and CI go on, and on the AMD host children run only under SVM: nested SVM under WHPX, and in CI what TCG can run (§8.2, the SVM backend row) | Pausing the work until an Intel host is available; holding PRs until their VT-x runs pass | The orchestrator decided it, and the owner confirmed it on 2026-12-04. On 2026-12-05 the owner stopped the Intel host, and the orchestrator made VT-x runs owed only. On 2026-12-06 the orchestrator approved the KVM lane for them. M8 runs on this host since 2026-12-04, and is on the critical path since 2026-12-05 (§9.3) |
| Merge freshness (2026-12-03, kept by the owner) | Before merging a PR that touches `crates/hv-partition/` or `fuzz/`, the merge captain merges `main` into it if `main` changed either since the PR's merge base, and merges it once that run passes | A merge queue (owner, 2026-12-02); widening the rule to every crate whose dependents another PR may break | Two PRs that each passed CI broke `main` five times on 2026-12-03, three times in hv-partition's proofs and once in `fuzz/`'s test doubles. The fifth break, a trait and its implementation in two crates, is outside the rule |
| VT-d identity domain's reach (2026-12-04, confirmed by the owner) | The root's identity domain maps nothing above the end of the memory that the platform describes, the highest among the first 4 GiB, RAM, hv's regions (the frame table's span), and the RMRRs. Its tables grow with the memory installed, and a device's DMA above that end, such as peer-to-peer DMA to another device's high BAR, faults, as under Linux's identity domain | Covering the whole address width, whose tables need about 1 GiB at 48 bits with 2-MiB pages, or at 39 bits with 4-KiB pages, more than the boot pool; sizing the boot pool from the DMAR | The orchestrator decided it while the owner was away, and the owner confirmed it the same day (#1234) |
| Platform lock bits' scope (2026-12-04, owner) | hv checks the lock bits against a table of host bridges, keyed by device ID and built from Intel's datasheets, and refuses every other host bridge. v0's bare metal supports only the families whose firmware sets MSR_BIOS_DONE's IA_UNTRUSTED, which makes the host bridge's memory-layout registers, MCHBAR, PCIEXBAR, and the VT-d register windows read-only outside SMM: some 11th-generation Intel Core lines and the 12th generation onward, as the table lists them. hv also requires SMRR to cover TSEG on every CPU, and the lock bits that each family still has (§4.2, `docs/bare-metal.md`) | Supporting the 6th to 10th generations, which lack IA_UNTRUSTED, through a root policy that confines the host bridge's configuration space | The owner reads the datasheets' "OS" access column as "outside SMM once IA_UNTRUSTED is set". QEMU's q35 has no such locks, so its scenarios set a development-only override (#1257, #1262, #1264, #1265) |
| Bare-metal testing (2026-12-04, owner) | A self-running USB stick: a staged ladder of boots, from a native probe to hv with the Linux root and then children, that records each stage on the stick, and a tool that turns the records into a report. hvloader arms the chipset's TCO watchdog, so that a hang ends in a reset. The machine-independent pieces come first. Nothing boots real hardware until the owner approves an iteration: one standing approval covers every boot of that iteration's plan on its image, and firmware and boot-order changes still need the owner's approval each time (§0.4, §9.4 `baremetal-laptop`, `docs/bare-metal.md`) | The owner's approval of every boot of hv (2026-12-01), which needs a person at each reset | The test machine isn't named yet |
| VMCS writes (2026-12-04, owner) | Options B and A, in that order. First a trusted model of what a VMCS holds: across VM exits and entries, it keeps the control and host-state fields that hv wrote, except those that an exit or hv's entry code updates, such as the VM-entry controls and host RSP; it keeps no guest field (#1332). It widens the VMX wrappers' trusted rows, and B and A rest T8 on it. Option B then skips the host-state and control writes that wouldn't change the VMCS (#1349, #1352); on 2026-12-21 the owner closed its PRs without merging them, and deferred it to a bare-metal measurement in v2 (#2084). Option A, its own stack, writes only the fields that changed since the VMCS last held them; it was to merge only after a before-and-after run on an Intel host showed its gain, but it failed that run on 2026-12-05, and its PRs were closed. Lazy guest reads, which the owner approved with A, wait: they need a new hardware claim (orchestrator, 2026-12-04, pending the owner; §6.2) | Writing every field at each entry, as hv did; waiting for an Intel host before B | Under nesting, each exit that hv completes costs about 170 traps to L0, and a UEFI child's boot takes about 230,000 exits, 196,000 of them CPUID. A cuts an exit that hv completes to about 70 VMCS accesses, from 169. With B and A in, `virt_hv`'s floor on periodic synthetic timers can retire (the next row) |
| UEFI children's synthetic timers (2026-12-04, confirmed by the owner) | `virt_hv` puts a floor on periodic synthetic-timer periods, 50 ms by default, configurable and off at 0 (`stimer_floor_ms`), as a documented v0 limitation, and UEFI children start with their APIC in x2APIC mode (#1137). The floor retires once exits are cheap enough (the VMCS-writes row). Retired 2026-12-05 (item 11, provisional): the backend's default is now no floor (nanvix/openvmm#173, pinned by #1712 at fb7566393); `stimer_floor_ms` stays, but on a nested Intel host the firmware's stack still overflowed with a 50 ms floor, and with 1000 ms the child still failed later in DXE, its exception unlogged, so no floor is known to be enough (#2108). Confirmed at `main` rather than at that head: on the Intel host, nested under WHPX, `child-azurelinux` passed with no floor in three of three runs on 2026-12-20 (#2624, for #2070) | The reference TSC page, which doesn't help; waiting for cheaper exits alone | A UEFI child's firmware acknowledges each 10 ms tick before it handles it and re-enables interrupts, so at a nested exit's cost the ticks nest until the DXE stack overflows. Linux's timer is one-shot and the firmware measures time itself, so only its timers get coarser |
| Halted children (2026-12-04, confirmed by the owner) | hv forces HLT exiting for children on every machine, so a child's HLT always exits: hv completes it, and the VMM gets the halt message, hv-spec's `Exit::Hlt` (§4.4, §4.6) | Letting a child's HLT run natively on bare metal, which leaves T7's "refused exactly when the state isn't valid" false for halted VPs | Nested VMX already forced it, so bare metal behaves as tested, and the VMM, which emulates the APIC, needs the halt exits to wake VPs anyway. One exit per child HLT (#1322) |
| Children's IA32_DEBUGCTL (2026-12-04, confirmed by the owner) | Where a partition's MSR policy holds IA32_DEBUGCTL, hv handles a child's writes itself: a write of LBR or BTF is accepted and ignored, so the MSR reads back 0, and a write of any other bit raises #GP. hv-virt's routing premise then holds, and v0's VP view needs no DEBUGCTL register (#1249) | Sending every write to the VMM; accepting BTF, which the VM-entry check reads, so T7 couldn't stay exact; a DEBUGCTL register in the ABI and hv-spec's view; forbidding DEBUGCTL in a policy, which isn't additive | As KVM does without LBR virtualization. A child's `PTRACE_SINGLEBLOCK` degrades to single-stepping (`docs/abi.md`). Stricter than the root's rule, which allows LBR and BTF |
| MSRs that children run natively (2026-12-04, confirmed by the owner) | All children share one MSR filter, so the MSRs that they run natively, such as STAR, never reach the VMM, even when `SetMsrPolicy` leaves them out. `docs/abi.md` lists them and says that `SetMsrPolicy` can't route them to the VMM: a clarification of ABI v0 (#1243) | Per-partition MSR bitmaps built at finalize, which come when a VMM needs to intercept one of them | hv switches those MSRs per VP, so nothing crosses partitions |
| The root's CR0.NW (2026-12-04, confirmed by the owner) | hv owns the root's CR0.NW, with the root's value in the read shadow: a MOV to CR0 that sets NW exits, and hv applies CD while it keeps NW clear, so no CPU ever runs with NW set, and the root reads back what it wrote. hv also clears CD and NW on the bootstrap processor at entry, before the APs copy its CR0, and T3 states it (§4.3, §6.2) | #GP on writes that set NW, which departs from the architecture; assuming the root never sets NW | With CD and NW set, a CPU's caches stop being coherent (SDM Vol. 3A, table 12-5), so hv's shared state on that CPU could read stale data (#1277, #1287, #1289) |
| hv's console port (2026-12-04, confirmed by the owner) | The root's port policy protects whichever COM port hv's console uses (`serial`, COM1 to COM4), and none when the console is off (§4.7) | Refusing to start unless the console is on COM1 or off; leaving it open until bare metal | Before, only COM1 was protected, so with hv's console elsewhere the root could write into hv's serial log (#1266) |
| Children's CPUs and IA32_SPEC_CTRL (2026-12-04, confirmed by the owner) | A CPU whose IA32_SPEC_CTRL controls differ from the boot CPU's runs no children: CPUID leaf 7.0's IBRS/IBPB, STIBP, and SSBD, leaf 7.2's PSFD, IPRED_CTRL, RRSBA_CTRL, DDPD_U, and BHI_CTRL, and on AMD leaf 8000_0008h's, compared in verified code (§4.4) | Clearing the missing bits before each child entry, which changes hv-vmx and hv-virt's model; making a child's writes of the MSR exit | It fails closed at no cost per entry; real parts, hybrid ones included, enumerate the same bits on every core (#1325, #1341) |
| T4's run loop, per CPU (2026-12-04, confirmed by the owner) | The proofs of the calls that change EPTs follow each CPU's trace through a hold, mirroring the shootdown protocol. Their hypotheses stay explicit in `docs/composition.md`: two facts about what fills read in physical memory, and two about the hold's timeline. The first timeline fact rests on `DirectMem`'s trusted store order; the second follows from verified protocol facts and the first, but discharging it needs every CPU's steps in one sequence, which the per-CPU traces leave out (§6.2) | A global event model of the hold's steps, about 900 lines; taking the shootdown protocol's facts as premises instead of following each CPU's trace | The run loop's glue builds each CPU's trace and owns the running clause (`world-switch`) |
| T7's run facts (2026-12-04, confirmed by the owner) | What a child's run leaves unproven, that IA32_DEBUGCTL is 0, the VP isn't halted, and its missing registers are 0, enters hv-virt's model only as facts that hv-vmx checks at every exit in verified code, with a defined failure path: no new trust and no hardware-model change (§6.2) | hv-vp checking them at the run's end, which leaves the missing-register fact open | A fact that would have to be assumed of the processor goes to the owner |
| Nested rep-call bound (2026-12-03, confirmed by the owner) | A rep call's time bound is a TSC deadline about 50 µs after the exit on bare metal, and 1 ms under a hypervisor (CPUID.1:ECX[31]), like the root's nested-only PAUSE exiting (§4.8) | Keeping a deposit's root invalidation round pending across continuations, which would hold deposited frames back between executions; revisited only if measurements on an Intel host need it | Under nesting, a root invalidation round finishing inside almost every deposit execution made a child's start take about 15 s (#679) |
| Physical validation and the Windows install (2026-12-18, owner) | "Defer all physical validation to v2. Use virtualized infrastructure now; keep physical checks tracked as unverified." "Defer the Windows installation work to v2." For #2084, nested Intel evidence informs the final land-or-close decision; #2397 still waits for physical timings in v2. Every physical check stays unverified, with its tracking issue labeled `deferred: v2`, and a nested run never counts as one (§8.4, §9.4) | A bare-metal iteration and the Windows install in v0 | Nested numbers are labeled as nested: hv under QEMU/WHPX, or under KVM on CI's KVM lane |
| CPUs without a fix against speculation (2026-12-22, owner) | hv refuses to start on a CPU that's known to lack a fix that its speculation mitigations need, such as IBPB, which verified code decides once the CPUs are online. It only warns where the CPU doesn't say whether it has the fix (TSA on AMD's family 19h, RFDS on some of Intel's CPUs), and below v0's floor for AMD's CPUs, where it runs no children. `hv.toml`'s `unsafe_missing_microcode`, off by default and documented as unsafe, has it warn instead, for test setups (§4.4) | Warning and running children there, as v0 did provisionally from 2026-12-05 on | hv goes by what the CPU reports. Most of CI's hosted runners hide the fixes, so the KVM lane's runs there set the override, and a TCG scenario proves the refusal (#2794) |

### 2.3 Corrections folded in while writing this handoff (2026-12-01)
- **Verus pin:** the latest release, `0.2026.11.29.f823b28`, requires **Rust 1.100.0**. The approved plan said
  1.98.1, which was the toolchain for releases from about September 2026.
- **Azure Linux 4 container:** the image is `mcr.microsoft.com/azurelinux/core:4` (pin `4-2026113001`). The
  `azurelinux/base/core` repository only has 3.0 tags.
- **QEMU:** the newest published Windows installer is 11.1.0. Several WHPX fixes land in 11.2 (§7.4).
- **`hv-abi`:** it stays plain Rust with zero dependencies, so it compiles inside the kernel and inside hvloader.
  The Verus spec of the ABI lives in `hv-spec` instead of in `hv-abi`.
- **New details:**
  - console ownership (§4.7);
  - an ESP image built by xtask instead of QEMU's vvfat (§7.4);
  - out-of-tree Rust module requirements (§7.3);
  - exit criteria for every todo (§9.4);
  - laptop findings (§3).

---

## 3. Environment snapshot (probed 2026-12-01)

### 3.1 Development laptop (not a bare-metal target, §2.1)

| Item | Value |
|---|---|
| Machine | An Intel workstation laptop with UEFI firmware |
| CPU | Intel Alder Lake hybrid, 14 cores / 20 threads |
| RAM | 64 GB |
| OS | Windows 11 |
| Hypervisor | Hyper-V is running, so Windows already uses VT-x |
| Firmware capabilities | VT-x and VT-d |
| WMI virtualization flags | `VirtualizationFirmwareEnabled=False` and `SLAT=False`. That's expected while a hypervisor is running; VT-x is on, because Hyper-V uses it |
| Serial port | None |

### 3.2 Tools

| Tool | State |
|---|---|
| rustup / cargo | Installed. Default `stable` is 1.98.0. Also installed: 1.89, 1.93, 1.95.0, 1.97.1, 1.98.1, 1.99.1, **1.100.0** (the Verus pin), nightly-2026-07-09, nightly-2026-09-26. Targets on `stable`: x86_64-unknown-none, x86_64-unknown-linux-gnu, x86_64-pc-windows-msvc, aarch64-*. **Missing:** `x86_64-unknown-uefi`; the targets on 1.100.0 weren't checked. *2026-12-01: `x86_64-unknown-none` and `x86_64-unknown-uefi` installed on 1.100.0* |
| Verus, Z3, verusfmt | *2026-12-01:* Verus `0.2026.11.29.f823b28` with Z3 4.16.0, and verusfmt 0.7.4, under `%LOCALAPPDATA%\hv\tools\` (`docs/dev-setup.md`) |
| QEMU | *2026-12-01:* 11.2.0-rc0 (version 11.1.90), with 11.1.0 as the fallback, under `%LOCALAPPDATA%\hv\tools\qemu\` (§7.2) |
| Windows Hypervisor Platform | *2026-12-01: functional.* `WHvGetCapability` reports the hypervisor present and `NestedVirtSupport=1`; `Win32_OptionalFeature` misreports the feature as disabled |
| Docker Desktop | 29.7.2, Linux engine on WSL2 (kernel 6.18.58.1-microsoft-standard-WSL2), 20 CPUs, about 31 GiB (`.wslconfig`: memory 32 GiB, default VHD 256 GiB). *2026-12-01:* privileged containers can use loop devices |
| git, gh, Python | git, an authenticated `gh` CLI, Python 3.14 |
| WSL2 | An Ubuntu distro exists but isn't used by this plan |

### 3.3 Implications
- **VT-d is present and enabled** on the laptop (DMA protection is available), and **APICv** is available on bare
  metal even if nested virtualization doesn't expose it.
- **Intel TXT may be enabled** on client platforms like this one, for example by Windows features that use a
  dynamic root of trust. hv must check `IA32_FEATURE_CONTROL` (lock bit, and the "VMX outside SMX" bit) and
  handle `GETSEC` per policy.
- **Booting anything else changes TPM measurements**, which can trigger disk-encryption recovery.
- **Device policy** may forbid disabling Secure Boot or booting unsigned code on a development machine, which is
  one reason bare metal uses a dedicated test machine. Confirm the test machine's policy with the user first.
- **Hybrid CPU:** P-cores and E-cores report different CPUID data (leaf 0x1A and others). Child CPUID must be
  normalized, and the RFDS mitigation matters on the E-cores.

---

## 4. Architecture

### 4.1 Overview

```mermaid
flowchart TB
    subgraph ROOT["Root partition: Azure Linux 4 (trusted, owns hardware)"]
        drivers["Native drivers for all physical devices"]
        hvctl["hvctl / libhv"]
        vmm["OpenVMM + virt_hv (one process per child)"]
        hvdrv["hvdrv.ko (/dev/hv)"]
    end
    subgraph CHILDREN["Child partitions (mutually distrusting)"]
        lin["Linux children"]
        win["Windows Server 2025 children"]
    end
    HV["hv (VMX root, Rust + Verus)<br/>frame ownership, EPT, VT-d, world switch, hypercalls"]
    HW["x86-64 hardware: VT-x, VT-d, APIC, devices"]
    hvctl --> vmm --> hvdrv
    hvdrv -- "VMCALL hypercalls" --> HV
    vmm -. "device emulation via forwarded intercepts" .-> CHILDREN
    ROOT --> HV
    CHILDREN --> HV
    HV --> HW
    drivers -- "passthrough, VT-d identity domain" --> HW
```

**Who owns what**
- **hv:** VMX root mode; each CPU's VMX state; the EPT and VT-d tables; the frame ownership table; hv's own
  memory.
- **The root:** all physical devices and their interrupts; it allocates child RAM, runs the VMMs, and is
  trusted by the children.
- **Children:** mutually distrusting. They see only virtual devices (device assignment comes later).

### 4.2 Boot flow
1. **Firmware starts hvloader** from the ESP. The removable-media path `\EFI\BOOT\BOOTX64.EFI` is used in QEMU and
   on USB sticks; `\EFI\hv\hvloader.efi` is used with a boot entry.
   - The loader reads `hv.toml` and loads `hv.elf`, the Azure Linux `vmlinuz` (from `kernel-hv`, a bzImage), the
     dracut initramfs, and the kernel command line.
   - The command line includes `root=PARTUUID=…` for the Azure Linux root filesystem: an NVMe or virtio disk in
     QEMU, the USB stick on the bare-metal test machine. hv appends `x2apic_phys` to it (§4.3).
   - The loader allocates hv-reserved memory, including a page below 1 MiB for the AP trampoline.
2. **The loader hands over to hv.** It collects the UEFI memory map, ACPI RSDP, SMBIOS, and the GOP framebuffer
   mode, and builds initial page tables for hv's entry (an identity map plus the hv image; hv replaces them in
   `hv-early`). Then it calls **ExitBootServices** and jumps to hv with a `BootInfo` record (`hv-abi::boot`).
3. **hv validates `BootInfo`** (verified code), once its own stack, descriptor tables, serial console, and log ring
   are up; only then does it start the GOP console, which clears the framebuffer that validation accepted. hv
   parses ACPI, **DMAR first**. It marks RMRRs and ACPI regions `Reserved` before it allocates anything. An invalid
   firmware table, DSDT, or FACS stops the boot in v0 (owner, 2026-12-02: fail closed, revisited if real firmware
   trips it).
   - **hv refuses to start while a chipset or firmware lock bit is open**, because the root could then remap
     memory or move the IOMMU's registers around hv. If QEMU's q35 leaves them open, hv needs an explicit,
     documented dev-only override.
   - **VT-d comes up as early as possible**, on every DRHD (IOMMU unit), with a root identity domain that
     excludes hv frames. If firmware already enabled VT-d for pre-boot DMA protection, hv takes it over. hv
     refuses to start unless every DRHD supports read and write draining and needs no write-buffer flush
     (RWBF = 0). On bare metal, it also refuses to start without a catch-all unit (`INCLUDE_PCI_ALL`), since
     devices that no unit covers do DMA untranslated; a development-only `hv.toml` override, off by default and
     documented as unsafe, covers QEMU, whose DMAR lists its devices explicitly (owner, 2026-12-02).
   - ATS, PRI, and PASID stay disabled. Invalidations use the queued interface, with wait descriptors that drain
     reads and writes.
   - hv only treats its own memory as DMA-protected after this step. The boot order is frame table → VT-d → the
     root's identity EPT → the root kernel's load (step 4), then hv's own page tables (2026-12-02). VT-d still comes
     first: before it come only what its bring-up needs, the frame table, the DMAR and memory map that it starts
     from, and hv's heap, which holds them. No later boot step turns root RAM into hv's frames, since the identity
     domain leaves out only the frames that are hv's when VT-d starts; at run time, a deposit hides each page from
     the domain itself.
   - hv then starts every AP with INIT-SIPI-SIPI and enables machine checks on it, then parks the SMT siblings in
     hv for good (SMT is off by default, §4.4). It switches the other CPUs' LAPICs to x2APIC mode and enables VMX
     on them.
4. **hv builds the root partition:**
   - an identity EPT (guest-physical address = host-physical address) over all RAM except hv-owned frames;
   - MMIO passed through, except the IOMMU registers;
   - root-owned copies of the RSDT and XSDT without DMAR (checksums fixed), with every RMRR and ACPI region
     marked reserved in the e820 map;
   - a VT-d identity domain that excludes hv frames;
   - a Linux `boot_params` (e820 map, cmdline, initrd, `acpi_rsdp_addr`, `screen_info` for efifb).

   Root vCPU *i* is permanently bound to physical CPU *i*. The BSP enters the Linux 64-bit entry point, with its
   LAPIC already in x2APIC mode.

   The root starts its APs by writing INIT and SIPI to its ICR (the interrupt command register): the x2APIC ICR
   MSR (0x830), the only APIC register hv intercepts. hv acts on INIT and SIPI aimed at a root vCPU, drops them
   for threads that aren't root vCPUs (the parked SMT siblings, by default), and sends every other IPI as written.
   - INIT and SIPI are **hv-level signals on every platform** (decided 2026-12-01): hv parks APs inside hv and
     emulates INIT and SIPI from the intercepted ICR writes, through a **verified INIT/SIPI state machine**. INIT
     resets the vCPU to the architectural INIT state; SIPI sets real-mode CS:IP from the SIPI vector and makes
     the vCPU active. The same path handles CPU hotplug re-INIT.
   - hv never relies on the wait-for-SIPI activity state (`IA32_VMX_MISC` bit 8), which nested VMX lacks
     anyway, along with the INIT IPIs that it drops for CPUs that run L2 (§7.5).

   A protocol checklist pins the Linux boot details: relocatable placement and alignment, `init_size`, address
   limits, `setup_data` for large e820 maps, and the entry register, GDT, paging, CR0/CR4/EFER, and IF state.
5. **Azure Linux boots** on (almost) bare hardware: dracut, then systemd, with the root filesystem mounted from
   disk. `modules-load.d` loads `hvdrv`, and the `hvctl` systemd units start OpenVMM processes for configured
   children.

Illustrative `hv.toml`; the format is finalized in `uefi-loader`:

```toml
# \EFI\hv\hv.toml
[hv]
image = '\EFI\hv\hv.elf'
log = "info"
serial = "com1"          # "none" on machines without a serial port
reserve_mib = 256        # hv-owned memory, allocated before ExitBootServices

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "root=PARTUUID=<uuid> ro console=ttyS1,115200 console=tty0 nmi_watchdog=0"
```

### 4.3 Root partition model
- **Trust:** the root is in the trusted base for its children, as in Hyper-V and Xen dom0. It can **never** reach
  hv memory, either from the CPU (EPT) or by device DMA (VT-d).
- **Interrupts:** the root uses the physical LAPIC directly, in x2APIC mode. With external-interrupt exiting off,
  interrupts reach its IDT natively.
- **LAPIC contract:**
  - hv switches every LAPIC to x2APIC mode before it starts the root, and presents each one as locked
    (`IA32_ARCH_CAPABILITIES` bit 21, `IA32_XAPIC_DISABLE_STATUS` bit 0), as firmware may on recent Intel CPUs.
    Linux then keeps x2APIC mode, although its ACPI view has no DMAR and so no interrupt remapping; without the
    lock, it would switch back to xAPIC mode during boot. An `IA32_APIC_BASE` write that would leave x2APIC mode
    gets the architectural #GP, and relocation is refused. Physical APIC IDs are exposed as-is.
  - The root uses x2APIC physical destination mode: hv appends `x2apic_phys` to its command line. Without
    interrupt remapping, Linux's default cluster mode programs MSIs and IOAPIC entries with only 8 destination
    bits, so device interrupts couldn't reach x2APIC IDs of 8 and up. Every root CPU's x2APIC ID must be below
    255, Linux's limit without interrupt remapping. hv's ICR handler still decodes both physical and cluster
    destinations.
  - Linux 6.18 takes its x2APIC-without-interrupt-remapping path (physical mode, APIC IDs ≤ 255) only under a
    recognized hypervisor, and hv hides the hypervisor bit, so on hv's root it crashes in `setup_IO_APIC`.
    `kernel-hv` carries one small, upstream-bound patch that makes a locked x2APIC without interrupt remapping
    take that path (owner, 2026-12-02; §7.3). It ships from `kernel-hv`'s `.hv1` release on (#695, #697), so the
    root boots without `noapic`, with its IOAPIC in use (under WHPX, #742); the owner submits the patch upstream.
  - hv intercepts only the x2APIC ICR (MSR 0x830), for INIT and SIPI (§4.2); other IPIs go out as written. There's
    no xAPIC MMIO trapping.
  - The root owns the physical LAPIC timer, LVTs, and TPR.
  - Children never touch the physical LAPIC (their APIC is virtual, with a TPR shadow or CR8 exiting), so the
    root's LAPIC state survives child execution.
- **NMI policy:**
  - hv owns the physical NMIs, which carry its kicks (2026-12-02): every guest that hv enters, the root and children
    alike, runs with NMI exiting and virtual NMIs. hv never enters a child without NMI exiting, and capability
    discovery refuses a CPU without virtual NMIs.
  - hv's cross-CPU requests use **generation-numbered mailboxes with acks and retries**.
  - The kick is an NMI, sent only to CPUs that must invalidate *now*:
    - for a child unmap, the CPUs currently running that child;
    - for root-EPT changes (deposits, MTRR writes), the CPUs currently running the root. These changes are rare,
      and deposits are batched.

    Everything else is invalidated lazily through per-CPU EPT-generation checks at dispatch or root entry.
  - NMIs that no mailbox explains are re-injected into the root as virtual NMIs.
  - **Restartable VM entry** (2026-12-02, #572, #575): the window from a per-CPU gate check to VMLAUNCH or
    VMRESUME is a restartable sequence. hv's NMI handler rewinds an RIP that it interrupts inside the window to the
    check, and an entry whose gate shows pending work returns without running the guest. So a kick that hv
    acknowledges in host mode just before an entry can't be lost, such as an INIT or SIPI latched for a root vCPU
    or a virtual NMI that the root is owed. Nothing else would catch it: nested VMX has no preemption timer, and
    interrupt-window exits never fire for an AP in `cli; hlt`, as a CPU that Linux took offline is. The window is
    trusted assembly with a `docs/TRUSTED.md` entry, and its protocol is verified abstractly.
  - The root initially runs with `nmi_watchdog=0`. Merged root NMIs are a documented limitation.
- **Memory types:**
  - hv builds a normalized host physical-type map from the fixed, variable, and default MTRRs plus firmware
    resources. RAM is WB and MMIO is UC unless the MTRRs say otherwise.
  - EPT IPAT is 0, so the root's PAT still applies: EPT UC combined with PAT WC gives WC, so WC framebuffers work.
  - The root's MTRR reads and writes are virtualized in one shadow for the whole root, since Linux programs the same
    MTRRs on every CPU. A write takes effect through two acknowledged invalidations of the root (orchestrator,
    2026-12-02, #558): hv splits the large pages that the new types cut, keeping their types, invalidates the root,
    changes the types, and invalidates the root again, so no CPU ever holds a large translation and a smaller one
    of another memory type for the same frame.
- **CPUID:** native, minus VMX and any feature hv can't support. The hypervisor bit is hidden by default, so the
  root behaves as on bare metal. hv's discovery leaves at `0x4000_0000..` are always present, for the root only
  (§4.8).
- **MSRs are default-deny** (owner, 2026-12-02): the root reaches only the MSRs in hv's reviewed table (about 70
  ranges), most of them natively, and any other MSR access gets #GP, which Linux tolerates. Some MSRs take
  addresses that EPT doesn't confine: Processor Trace's output and the hardware-feedback pointer are physical
  addresses, and PEBS can keep writing to its debug-store area, a linear address, while hv runs. Through them, the
  root could make the CPU write hv's or a child's memory, and new CPUs keep adding such MSRs.
- **Intercepts are otherwise minimal:**
  - VMX and feature-control MSRs;
  - MTRR reads and writes (virtualized and folded into EPT memory types);
  - `IA32_APIC_BASE` writes, reads of `IA32_ARCH_CAPABILITIES` and `IA32_XAPIC_DISABLE_STATUS`, and the x2APIC
    ICR (the LAPIC contract);
  - microcode loads (blocked; hv-managed early microcode comes later);
  - `IA32_MISC_ENABLE` writes: bits 18 (MONITOR/MWAIT) and 22 (the CPUID maximum-leaf limit), which change the
    CPUID results that hv reads, and bit 34, which would turn off no-execute paging for hv too, keep their boot
    values. A write that changes one gets #GP, and the other bits pass through (owner, 2026-12-02);
  - ACPI sleep requests: only S5 (poweroff) passes, and S3 and S4 are refused; without an S5 value in the DSDT,
    hv refuses every sleep request (fails closed). hv refuses to start if the root could sleep around that policy,
    through a sleep control register that it doesn't police, or a PM1 control block outside I/O space, and it
    drops a write of `S4BIOS_REQ` to `SMI_CMD`, firmware's S4BIOS request (owner, 2026-12-03, #608);
  - VMCALL: hypercalls from the root kernel, and #UD from root user mode (CPL 3);
  - XSETBV and `IA32_XSS` writes: the root may enable only the XSAVE states that hv supports and switches, XCR0
    `0x602E7` (x87, SSE, AVX, AVX-512, PKRU, and AMX) and `IA32_XSS` `0x11800` (the CET user and supervisor
    states, and HWP). Enabling any other state gets #GP, so Processor Trace, PASID, user interrupts,
    architectural LBRs, and HDC stay hidden (owner, 2026-12-02);
  - CR accesses, GETSEC, and INVD, which hv runs as WBINVD, since INVD would also discard hv's dirty cache lines.
    hv never intercepts the root's WBINVD, on any platform (`root-vmx`). The root's ENCLS, untrapped in v0 since SGX
    is hidden from the root (owner, 2026-12-02), is set to exit at every leaf wherever the processor allows ENCLS
    exiting, and hv answers each exit with #UD (`perf-hardening`, #2400).
- **CR0.PE and CR0.PG belong to hv** on every machine, not only under nesting (2026-12-02, #684). Through the CR0
  guest/host mask, only a MOV to CR0 that toggles one of them exits, and so does an LMSW that sets PE. hv applies
  the write as the processor would, to CR0 and EFER.LMA, and the IA-32e-mode entry control follows LMA (#623). It
  raises #GP where the hardware model says, and for clearing NE, as a write that doesn't exit would get; it flushes
  the vCPU's TLB after a change of PG and after INIT; and it resets the platform on a CR0 write that would leave it in legacy PAE paging,
  which needs the PDPTEs loaded and which a 64-bit Linux never uses. Under WHPX, a root AP's `mov cr0` that sets
  PG with EFER.LME set kills the VP at L0 unless hv intercepts it.
- **Under nested VMX** (§7.5):
  - HLT, MWAIT, and MONITOR exiting are forced on, and hv hides MONITOR and MWAIT from the root's CPUID.
  - hv resumes the root in the HLT activity state after a HLT exit only when no hypervisor runs below it
    (CPUID.1:ECX[31] clear), as on bare metal. WHPX fails every VM entry in that state as invalid guest state
    (exit reason 0x80000021), although `IA32_VMX_MISC` bit 6 advertises it. So under nesting, a halted root vCPU
    re-enters active past its HLT, and the root's idle loop spins through HLT exits, which is acceptable for
    development and testing (2026-12-02, #614).
  - PAUSE exiting is on for the root (2026-12-03). An interrupt for a vCPU that runs the root waits for the vCPU's
    next exit to hv, and Linux's busy loops (`idle=poll`'s, the csd waits, spinlocks) spin on PAUSE, so each spin
    exits and lets the interrupt in. WHPX offers no PAUSE-loop exiting, so every PAUSE exits. Under KVM, which
    delivers such an interrupt at once, the root's PAUSE doesn't exit (2026-12-06): each exit would cost a trapped
    world switch there. The root's interrupt model is unchanged (§7.5).
- **Root failures:** a root triple fault, or a root EPT violation (an access to hv's frames or to the IOMMU's
  registers, which the identity EPT doesn't map), is a platform failure: hv panics instead of injecting a fault
  into the root (owner, 2026-12-02). hv's panic path always resets the platform explicitly (port 0xcf9), or, when
  CPUID reports a hypervisor, ends QEMU through `isa-debug-exit`, because under QEMU/WHPX a triple fault of hv
  itself hangs the VM.

### 4.4 Children and the world switch (root-dispatched)
- The VMM thread disables interrupts, then `hvdrv` issues `DispatchVp`. hv saves the root context, loads the
  child's VMCS (the VMX control structure), and runs the child.
- The child exits back to the root on any VMM-bound intercept or on **any physical interrupt**. External-interrupt
  exiting is on and acknowledge-on-exit is off, so the interrupt stays pending and the root takes it natively when
  it re-enables interrupts. This matches KVM's semantics, and signals, IPIs, and rescheduling just work.
- **Bounded time in hv** (owner, 2026-12-02): a dispatch also returns to the root after hv reflects an exception
  whose exit interrupted another event delivery (IDT-vectoring information valid), and after 64 consecutive exits
  that hv handled itself. `DispatchVp` reports both returns as `interrupted`, since they carry nothing for the VMM
  (#555). Returning to the root doesn't change the child's state, except that a reflected event stays pending for
  its next entry, and the run loop below takes interrupts, signals, and rescheduling before it dispatches again.
  So a child can never pin a physical CPU in hv, even in an exception-delivery loop (CVE-2015-5307,
  CVE-2015-8104), and the normal path costs nothing.
- **Run-loop protocol in `hvdrv`:**
  1. Disable preemption, then interrupts. `kernel-hv` is `PREEMPT_VOLUNTARY` without `PREEMPT_COUNT`, where
     `preempt_disable` is only a compiler barrier, so disabling interrupts is what guards the loop
     (`docs/r4l-notes.md`).
  2. Check pending signals, `need_resched`, and the `immediate_exit` / kick flags.
  3. Mark the per-CPU state as "in child", while holding off CPU hotplug.
  4. Issue `DispatchVp`.
  5. Clear the per-CPU state, re-enable interrupts (a physical interrupt that ended the run is taken here),
     re-enable preemption, and loop.
- **VP run-owner state machine** (verified, atomic): `Idle` → `Running(cpu)` → `Idle`, so a VP never runs on two
  CPUs at once.
- **State switch obligations are generated from the CPUID/MSR allowlist:**
  - general registers, FS/GS base, `KERNEL_GS_BASE`, the syscall MSRs, PAT, DEBUGCTL, debug registers, CR2,
    TSC_AUX, SPEC_CTRL;
  - XSAVE/XSAVES state including `IA32_XSS` and PKRU.
  - In v0, children don't see AMX/XFD, PKS, CET (shadow stacks and IBT), WAITPKG, Intel PT, LBR, or the PMU, so
    hv switches none of their state (owner, 2026-12-02). hv owns CR0.CD/NW and the CR4 enables of KL, CET, PKS,
    UINTR, and FRED for children (#646), so no child can turn them on. hv also owns a child's CR0.PG: every MOV to
    CR0 that changes PG exits, and hv emulates the whole write as it does the root's (§4.3), with no message to the
    VMM and no v0 limitation (2026-12-03, confirmed by the owner). That lands on `world-switch`'s line (#1025). A
    feature stays masked until every register, VMCS field, reset value, and migration rule for it is implemented
    and tested.
  - XSAVE areas are sized from CPUID.(EAX=0xD,ECX=0):ECX, the maximum for all supported features. They're never
    sized from EBX, which depends on the current XCR0 (and QEMU 11.1 under WHPX reports it wrongly, §7.4).
- **Speculation mitigations on partition change:** IBPB on both directions of every dispatch, root to child and
  child to root (owner, 2026-12-02: enhanced IBRS doesn't separate guests, and the root is a guest too); VERW
  where needed (RFDS affects the Alder Lake E-cores); RSB fill; and BHI. hv refuses to start on a CPU that's known to
  lack a fix that they need (owner, 2026-12-22, #2794).
- **SMT is off by default:** only one hardware thread per core runs partitions, and hv parks the siblings for good
  (§4.2), so no sibling thread runs another partition. Enabling SMT is an explicit opt-in (`[hv] smt` in
  `hv.toml`): every thread then runs a root vCPU, and isolation between siblings comes from Linux core scheduling
  in the root, where `hvctl` starts each partition's VMM under a core-scheduling cookie of its own, which its VP
  threads inherit, and Linux gives a core's other threads only tasks with the same cookie as the one it picks, or
  idle. The time until a sibling takes the reschedule interrupt that a pick sends it, and the root's kernel contexts
  on a sibling, stay residual risks (`docs/threat-model.md`). Both come with `perf-hardening` (2026-12-02, #2399).
- **VMCS migration:**
  - Start with VMCLEAR on every return to the root.
  - Track launch state (VMLAUNCH vs. VMRESUME) per VMCS. A VMCS may only be loaded on a new CPU after the old CPU
    acknowledges its VMCLEAR.
  - Optimize to lazy cross-CPU VMCLEAR later (`perf-hardening`).
- **VPIDs** (owner, 2026-12-02; `perf-hardening`, 2026-12-18, #2398): the root keeps its own VPID, and under VMX
  each child's VP has one of its own, which no other VP of its partition has: VP i of partition p takes
  3 + (p mod 255)·256 + i for its life. v0 first gave all children one VPID, which SVM's children still share, since
  SVM's processors map it to ASIDs on each CPU. A dispatch invalidates the VP's VPID on its CPU (INVVPID
  single-context) unless the VP last ran on that CPU and, since then, hasn't had its registers or state set by a
  call. Such a call can change the VP's paging state (CR3, for example) without the invalidation that the guest's
  own change would bring, and a VM entry doesn't invalidate either. Other VPs' runs on the CPU meanwhile don't
  matter, since they cached under other VPIDs or another partition's EPT root; under the shared tag, the dispatch
  also invalidates it where another VP ran on the CPU last. When a VPID passes to another VP, each CPU drops its old
  translations under the VPID and the nested root before the new VP uses them there: a VP that is deleted and
  created again counts as a new one, whose first dispatch on each CPU invalidates its VPID there, and another
  partition's VPs use a VPID only under their own EPT root, which hv reuses only after the retire protocol has
  purged it from every CPU (T4) (`docs/architecture/partitions-and-world-switch.md`). Partitions stay isolated by
  the EPT-root (EP4TA) tag on every cached guest-physical and combined mapping, and an EPT root is reused only after
  the retire protocol has invalidated it on every CPU (T4). So a bug in the flush rule could only confuse one
  partition's VPs, never leak across partitions. `child-smoke` asserts that the narrowed rule skips the INVVPID on
  a VP's unchanged return: under VMX, the first VP's return to the bootstrap processor, after the second VP ran
  there, takes none, as it did on both of the KVM lane's Intel jobs, nested (lane run 50456108373). Even nested, a
  run shows only that hv skips the flush, since the hypervisor below flushes on every change of VPID anyway: the
  saving on bare metal, and the check that the narrowed rule is enough there, are deferred to v2, unverified (#2111,
  `docs/perf.md`).

### 4.5 Memory model
- **Frame ownership table** covering all RAM. States: `Hv`, `Root`, `Shared(Root, P)`, `HvPool` (deposited by
  the root), and `Reserved`/MMIO. This table is the core verified invariant. It takes 2 bytes per frame up to
  max(4 GiB, the end of the memory map's last RAM or hv region); every frame above that is `Reserved`, and MMIO
  that hv keeps above it makes hv refuse to start (2026-12-02, #546).
- **Child RAM** is memory OpenVMM allocates in the root. `hvdrv` pins it (`pin_user_pages`, `FOLL_LONGTERM`), and
  `MapGpaPages` places it in the child's EPT. hv checks that every frame is root-owned RAM. With the large-page flag
  (as the TLFS's `HV_MAP_GPA_LARGE_PAGE`), each rep entry maps one 2 MiB-aligned, physically contiguous root range
  to a 2 MiB-aligned GPA; `hvdrv` uses it where its pinned memory is 2 MiB contiguous, and 4 KiB entries elsewhere.
  Unmap and protect take the flag too, a large page per rep, and hv maps, protects, and unmaps a large mapping
  whole: a 4 KiB rep on a page inside one fails with `INVALID_PARAMETER` (#471). So hv never splits a large
  mapping, and unmapping never needs memory. Unless every CPU enumerates `PSCHANGE_MC_NO` (no iTLB multihit) and
  supports 2-MByte EPT pages (#781), hv backs a large mapping with one table of 512 4 KiB entries, each with the
  mapping's rights, instead of a 2 MiB leaf, so a large map there may take a third pool frame; the ABI and the
  mapping's view stay the same (owner, 2026-12-02). Protect and unmap rewrite those entries one at a time, so
  every translation is the old one or the new one, and T4 holds after the final invalidation. While a protect that
  widens rights runs, a child's EPT violation can therefore be spurious: hv's child exit path re-checks the current
  EPT and resumes the VP when it now allows the access, instead of reporting the violation to the VMM (2026-12-02,
  #578).
- **No child-to-child sharing:** a `Shared` frame names exactly one child, so no frame is reachable by two children
  (T1), and a child reaches only frames it owns or `Shared(Root, itself)` (T10). Sharing between children is
  excluded, with no future support planned. In v0, all child RAM is `Shared(Root, P)`.
- **Root devices may DMA into child RAM (v0):** child RAM stays in the root's VT-d identity domain, because
  children trust the root, and OpenVMM's backends can do zero-copy I/O. No device reaches `Hv` or `HvPool`
  frames.
- **Unmap protocol** (verified, T4):
  1. Take the lock that serializes every partition and memory hypercall in v0 (owner, 2026-12-02); per-partition
     mapping locks come later.
  2. Clear the EPT entries and bump the partition's EPT generation.
  3. Kick every CPU running one of the partition's VPs and wait for acks. Those CPUs run INVEPT before they
     re-enter; idle CPUs flush lazily on their next dispatch, using generation checks.
  4. Only then return success, after which `hvdrv` unpins the frames.

  Process teardown follows the same path.

  T4 is assembled in hv-partition (2026-12-03) from hv-ept's facts about what each memory of a child's tables
  translates, hv-partition's coverage invariant, and the CPUs' shootdown state, which hv-shootdown's verified
  protocol gives through a port contract. hv-hypercall states T4 from hv-partition's one exported fact, and the
  assembly adds no trusted assumption. A walk that hardware makes while hv edits a table reads each level at its
  own moment. hv-hwspec's TLB model already treats such a walk as a chain of fills, one per level, so the proofs
  cover it with no new hardware model (2026-12-03).
- **hv metadata** (EPT tables, VMCS, VP state) comes from a boot-time pool plus **pages the root deposits**.
  Children's metadata comes only from deposits, and free frames sit on a fixed-capacity stack. Its capacity is 1/64
  of the root's RAM frames by default (with 64 GiB of RAM, up to 1 GiB of pool pages), and an `hv.toml` key
  overrides it (2026-12-02). The partition table holds 256 partitions by default, and another `hv.toml` key
  raises that up to `hv-mm`'s limit of 16,384, since each slot costs boot-pool memory and shootdown state
  (2026-12-02). The root takes one slot, and when the table is full, `CreatePartition` fails with `NO_RESOURCES`,
  since no deposit would help (owner, 2026-12-02).
  - Deposits are accepted only from a dedicated `hvdrv` allocator: pages that were never DMA-mapped and stay
    allocated until they are withdrawn.
  - On deposit, hv removes the pages from the root's EPT, invalidates the root context on all CPUs (lazy
    generation plus NMI kicks), and invalidates the IOTLB with drain before using the pages.
  - Every frame that returns to the pool, from a deleted VP or partition, a pruned table, or anything else that
    hv frees, is zeroed before hv reuses it or the root withdraws it, so withdrawn pages are zero (owner,
    2026-12-02).

### 4.6 Exits and I/O
- **Handled inside hv:**
  - CPUID (a per-VP policy table pushed by the VMM, because some leaves carry the VP's APIC ID);
  - XSETBV, CR accesses, and policy-bound MSRs;
  - external interrupts, the preemption timer, and interrupt/NMI windows. Nested VMX has no preemption timer, so
    the root's own LAPIC timer bounds guest time there: any physical interrupt ends a dispatch (§4.4, §7.5);
  - VMX instructions (inject #UD), and MONITOR and MWAIT, which the child's CPUID hides (inject #UD);
  - #AC and #DB, which hv always intercepts for children, whatever the VMM configures, and reflects back: without
    the intercept, a guest can hang the CPU in an exception-delivery loop with no exit (CVE-2015-5307,
    CVE-2015-8104). With it, every delivery exits to hv. When such an exit interrupted another event's delivery,
    as it does in those loops, hv returns the CPU to the root after the reflection; an ordinary reflected #DB or
    #AC re-enters the child, under the 64-exit bound (§4.4);
  - triple faults (reported to the VMM).
- **Forwarded to the VMM in the per-VP run page:**
  - port I/O;
  - MMIO to unmapped GPAs, with up to 15 instruction bytes fetched through a **verified guest page-table walker**
    plus a register snapshot; OpenVMM's `x86emu` emulates the instruction;
  - unknown MSRs, including Hyper-V synthetic MSRs;
  - VMCALL (Hyper-V hypercalls, handled by OpenVMM's `hv1` emulator);
  - HLT, which hv completes before it exits.
- **Child interrupts, stage A:** OpenVMM's user-mode LAPIC (`virt_support_apic`) plus its IOAPIC, PIC, PIT, and RTC
  emulation. hv injects events at dispatch time. The VMM gets an interrupt- or NMI-window exit only when it asks
  for one; hv opens the windows its own injections need.
  - **Run cancellation:** an `immediate_exit` flag in the run page, plus a signal or IPI to the VP thread. The
    physical interrupt forces a child exit, and `hvdrv` returns `-EINTR`.
  - Device threads assert interrupts into the user-mode APIC and then kick the target VP.
  - HLT exits go to the VMM, which waits on its APIC timers and events.
  - Guest-memory access uses OpenVMM's `GuestMemory` over the pinned mappings, and the VMM walks guest page
    tables for emulation in user mode, as `virt_mshv` and `virt_whp` do. (KVM emulates MMIO in the kernel, so
    `virt_kvm` gets decoded MMIO exits and doesn't walk.)
  - *2026-12-01:* `openvmm-backend-spike` pinned these contracts down for ABI v0 (`docs/openvmm-integration.md`,
    §4.8).
- **Child interrupts, stage B:** a **verified vLAPIC inside hv** (`vlapic-hv`):
  - x2APIC and xAPIC modes; the APIC timer's three modes on `hvdrv`'s hrtimer at the deadline that hv reports, and
    later on the VMX preemption timer where the CPU has it (2026-12-06);
  - IPIs, including INIT/SIPI;
  - APICv and posted interrupts when the CPU has them;
  - halted VPs that sleep in `hvdrv`; at first, a VP that another VP's IPI wakes is woken through the sender's
    DispatchVp, which returns the VPs to wake (2026-12-06);
  - wake-ups to the root through a virtual "hv-ctl" PCI device with MSI-X, on a PCI segment of its own that the
    root's ACPI view describes (provisional, 2026-12-06; `docs/architecture/hv-ctl.md`).

### 4.7 Consoles and logging
- **hv owns its console's COM port:** COM1 (0x3F8) by default and in QEMU, or the one that `serial` picks, up to
  COM4. The root's I/O bitmap blocks that port's eight registers: reads return 0xFF and writes are dropped, so Linux
  finds no UART there. With the console off, hv blocks none (2026-12-04, #1266). The root uses COM2
  (`console=ttyS1,115200`). QEMU gets two serial ports: `-serial file:hv.log -serial file:root.log`.
- **Log ring:** hv keeps an in-memory log ring, which the root reads with the `LogRead` hypercall (`hvctl log`).
- **GOP framebuffer:** hv draws a text console until it starts the root. After that, the framebuffer belongs to the
  root (efifb/simpledrm, from `screen_info`), and hv draws only on panic.
- **Machines without a serial port**, which the bare-metal test machine may be: diagnostics come from GOP, the log
  ring, and a persistent log region that survives warm reboot (`crash-diagnostics`).

### 4.8 Hypercall ABI v0 (hv's own, TLFS-style)
- **Discovery:** CPUID `0x4000_0000..` returns the vendor signature, version, features, privileges, limits (at
  most 256 VPs per partition and 48-bit guest-physical addresses in v0, #563, and the partition table's cap), and
  the TSC frequency. Only the root sees these leaves: for a child, the hypervisor leaves `0x4000_0000`–`0x4FFF_FFFF`
  belong to its VMM, which puts the HV#1 leaves there.
- **Versioning:** ABI v0 is tagged `abi-v0` (owner, 2026-12-02). Later changes are additive (calls, fields, and
  message types that feature bits announce) or go into a later version, and `docs/abi.md` says which. A doc-only
  clarification that adds no status code and changes no layout or defined behavior stays v0; a change to a
  layout, a status code, or a defined result goes to the orchestrator first (2026-12-03).
- **Calling convention** (TLFS style, decided 2026-12-01): VMCALL.
  - `RCX` is the control word: the call code in bits 0–15, the fast flag in bit 16, the rep count in bits 32–43,
    and the rep start index in bits 48–59.
  - `RDX` and `R8` hold the input and output page GPAs, or carry fast-call register data.
  - `RAX` returns the status plus the number of reps completed.
  - Rep calls are time-bounded: when the time is up, hv returns to the root without advancing RIP, with the start
    index updated, so the same VMCALL resumes the call; hv copies and checks the input again each time. When the
    call completes, hv advances RIP past the VMCALL. The bound is a TSC deadline about 50 µs after the exit, or 1 ms
    under another hypervisor (CPUID.01H:ECX[31], decided 2026-12-03: nested VMX makes exits and table writes so
    much slower that 50 µs would leave each execution little more than one rep, and each deposit execution ends
    with a root invalidation round), which hv checks after each completed rep; it stops there only while reps
    remain and once it has completed at least one rep, so every re-execution makes progress
    (`docs/architecture/hypercall-interface.md`).
  - Only `hvdrv`, in the root kernel, calls hv: a VMCALL from root user mode (CPL 3) gets #UD.
- **Layouts:** the exit messages in the run page and the register names use the TLFS layouts, so `virt_hv` reuses
  `virt_mshv`'s decoding. Call codes and semantics stay hv's own: there's no Microsoft hypervisor ABI
  compatibility (§2.2).
- **Root-only calls:**
  - partitions: create, delete, get/set properties, finalize. Create fails with `NO_RESOURCES` when the partition
    table is full (owner, 2026-12-02). Delete takes only an empty child, with no mapped guest pages and no VPs, so
    every call does bounded work and hv has no "deleting" state: `hvdrv` tears a child down with unmap, delete for
    each VP, delete, and then withdraw;
  - memory: deposit and withdraw, where a withdrawal never needs memory, so it never fails with
    `INSUFFICIENT_MEMORY` (#634), and the pages that it returns are zero (owner, 2026-12-02); map, unmap, protect,
    and query GPA ranges (rep calls);
  - vCPUs: create and delete VPs, where a new VP starts in the architectural power-up state (Intel SDM Vol. 3A,
    Table 10-1) and a register keeps its reset value until the VMM sets it or the VP runs (#576); `DispatchVp`;
    get/set registers and state (XSAVE, APIC), where a get into too small a buffer fails with
    `INSUFFICIENT_BUFFER` but still reports the state's size, so a VMM asks for the size first, with no buffer
    pages (2026-12-02);
  - `TranslateGva` (read only: v0 rejects the "set accessed/dirty bits" option with `INVALID_PARAMETER`), assert
    interrupt / inject event, set the per-VP CPUID policy and the MSR policy;
  - `LogRead`, `Stats`. `Stats` also has a root-only `FRAMES` scope, an additive change: a census of the frames of
    each class, from counters that `hv-mm` keeps and proves sum to the frame count (2026-12-03, confirmed by the
    owner).
- **What `DispatchVp` enters** (2026-12-03, confirmed by the owner): a VP whose registers
  and activity state the platform can enter. hv-spec models that set as `Platform::enterable`, fixed at boot, so
  the model stays VMX-free; for any other state, `DispatchVp` fails with `INVALID_REGISTER_VALUE` without entering
  the VP. hv-virt's VM-entry `check` is exact, and acceptance depends on the registers alone: the interrupt shadow
  is kept in a canonical form, and pending debug exceptions are a VP register (TLFS
  `HvX64RegisterPendingDebugException`), an additive ABI change. In v0, `DispatchVp` also refuses 32-bit PAE paging
  mode (CR0.PG and CR4.PAE set, EFER.LMA clear), whose VM entry needs the page-directory pointers. v0's children
  are 64-bit and never stop in that mode, and a later change that loads the pointers through the verified walker
  lifts the refusal.
- **Children:** no native hv calls at first. Hyper-V-style calls are forwarded to the VMM: a child's VMCALL exits
  with `HYPERCALL_INTERCEPT` at any CPL, and the VMM completes it through the register page (2026-12-03,
  `hyperv-enlightenments`).
- **What OpenVMM needs** (`openvmm-backend-spike`, `docs/openvmm-integration.md`, 2026-12-01):
  - CPUID is set per VP, because several leaves carry the VP's APIC ID.
  - Unmapping a range that covers whole earlier mappings never fails, even when the range also covers pages
    that were never mapped, so hv needs no memory to unmap: it handles a large mapping only whole, with the
    large-page flag, and never splits one (§4.5).
  - Only `hvdrv` reads the run page's `immediate_exit`, and it returns `-EINTR`; hv needs no kick call.
  - Stage A forwards APIC MMIO, `IA32_APIC_BASE`, the x2APIC and synthetic MSRs, VMCALL, and HLT.
  - OpenVMM's user-mode APIC has no TSC-deadline mode, so `virt_hv` hides it in CPUID.
  - Emulation walks guest page tables in user mode, so `TranslateGva` is optional (a debugger aid and a
    differential-testing oracle for the verified walker).
  - Reference time needs the TSC frequency and a per-partition TSC offset. Writing any VP's TSC register sets that
    partition-wide offset, as in Hyper-V, so all VPs of a partition share one offset (owner, 2026-12-02).
- **The `hv-abi` crate** is plain Rust: no dependencies, no Verus macros, `no_std`, and an MSRV at or below the
  kernel's rustc (1.94.1). Verified code sees it through the dedicated `hv-abi-verus` crate, whose constants are
  checked against `hv-abi` at compile time (decided 2026-12-01).
  - It is shared by hvloader, hv, `libhv`, and `hvdrv`. `hvdrv` includes it with `#[path]`, because Kbuild can't
    use Cargo crates.
  - The **ABI semantics are specified in `hv-spec`** (an `abi` module), and the ABI is documented in
    `docs/abi.md`.

### 4.9 Root-side software (Azure Linux 4)
- **`kernel-hv`:** the Azure Linux 4 kernel (6.18 LTS) rebuilt with a config overlay and one upstream-bound patch:
  - `CONFIG_RUST=y`. Azure Linux's kernel config already records an available toolchain: rustc 1.94.1
    (`CONFIG_RUSTC_VERSION=109401`) and LLVM 21.1.8 (`CONFIG_RUSTC_LLVM_VERSION=210108`).
  - Drivers for QEMU devices and for the bare-metal test machine. For client hardware like the development
    laptop's, that's i915/xe, iwlwifi, NVMe, USB, and I2C-HID.
  - One small source patch, bound for upstream: a locked x2APIC without interrupt remapping falls back to physical
    mode with APIC IDs ≤ 255, so Linux can set up the IOAPIC on hv's root (§4.3; owner, 2026-12-02).
  - It tracks Azure Linux's monthly kernel updates. We plan to propose `CONFIG_RUST=y` upstream so stock kernels
    eventually work.
- **`hvdrv`:** an out-of-tree **Rust-for-Linux** module, built against `kernel-hv-devel` and packaged as the
  `hvdrv-kmod` RPM.
  - It exposes `/dev/hv` (owner, 2026-12-02; `docs/hvdrv.md`), which is root-only. A VMM opens it once, and each
    open file manages only the partitions it created, named by hv's partition IDs. It pins memory, runs VPs, and
    handles signals and `need_resched`.
  - Typed ioctls cover whatever owns kernel resources or root frames: partitions, `MAP_GPA` and `UNMAP_GPA` (in
    bytes), VPs and their `mmap`ed run pages, `RUN_VP`, VP state, and `GET_INFO`. So no root frame ever comes from
    user space. There are no protect or query ioctls: OpenVMM changes rights by mapping again.
  - `MAP_GPA` pins for writing, except that it pins a range that the child gets without write rights for reading
    alone, if the VMM could make that memory writable itself: private anonymous memory, or a shared memfd or shmem
    mapping with `VM_MAYWRITE` that isn't sealed. It refuses any other range without write rights, and it checks
    and pins each batch under one hold of the mmap lock (`pin_user_pages` with `FOLL_LONGTERM`). So a child never
    writes memory that its VMM couldn't (owner, 2026-12-03, #934's option (c)).
  - One allowlisted `HVCALL` pass-through, encoded with `hv-abi`, carries the value-only calls, such as
    properties, registers, the CPUID/MSR policy, `AssertInterrupt`, `LogRead`, and `Stats`: hv validates the
    values, and `hvdrv` checks that the partition is the file's.
  - `RUN_VP` returns `EINTR` on a signal, never `ERESTARTSYS`. An ioctl that makes hypercalls reports in its
    argument the exact `HV_STATUS` of the one that failed, except `DELETE_PARTITION`, whose teardown can finish
    after the ioctl returns. The ioctl type is `0xB9`.
  - `CREATE_PARTITION` fails with `ENOSPC` when hv's partition table is full (`NO_RESOURCES`; owner, 2026-12-02).
    For any call, `hvdrv` stops depositing after 4 deposits in a row that let it complete no rep, and fails it
    with `ENOMEM` (#723).
  - A udev rule creates the device node, plus an SELinux policy module if SELinux is enforcing.
  - Build rules are in §7.3: a small C file inside the module wraps only the kernel functions that are macros or
    inline in C, and `hvdrv` stays unsigned for now (owner, 2026-12-02).
- **`libhv`:** a safe Rust API over `/dev/hv`. It builds with Rust 1.100.0 and with OpenVMM's 1.97.1, because
  `virt_hv` links it (decided 2026-12-01).
- **`hvctl`:** the CLI (list, create, start, stop, pause, resume, destroy, console, log, stats).
  - It reads TOML manifests from `/etc/hv/partitions/`, and one systemd unit per partition
    (`hv-partition@.service`) supervises the OpenVMM processes.
  - In v0, `hvctl stats` shows hv-wide counters only: a partition's own counters stay readable only through its
    VMM's `/dev/hv` file, under the one-file-per-VMM rule (2026-12-02).
  - It ships in the `hv-tools` RPM.
- **`hv-testvmm`:** a tiny VMM for early bring-up tests, which loads flat test payloads with a port-I/O console.
- **OpenVMM fork:** a git submodule at `third_party/openvmm` containing `virt_hv`, modeled on `virt_kvm` and
  `virt_mshv`. It's built in the Azure Linux container (glibc 2.42) as the `openvmm-hv` RPM. We aim to upstream
  it.
- **Images**, built by the Azure Linux Image Customizer (a privileged container on Docker Desktop):
  - **Root disk:** Azure Linux 4 plus `kernel-hv`, `hvdrv-kmod`, `hv-tools`, and `openvmm-hv`, on a 4 GiB disk.
    - The kernel command line includes `nmi_watchdog=0`, the console settings, `mem_sleep_default=s2idle`,
      `nohibernate`, and optionally `isolcpus`/`nohz_full`.
    - Serial autologin, and SSH with a key generated at build time; no password. The systemd units.
    - The disk keeps its own ESP with Azure Linux's normal boot path, for recovery boots without hv.
  - **Bare-metal USB image:** an ESP holding `hvloader`, hv, `vmlinuz`, the initramfs, and `hv.toml`, plus the root
    partition.

  `xtask` extracts `vmlinuz` and the initramfs for the hv ESP.
- **Linux children:**
  - a minimal direct-boot kernel and initramfs for fast CI;
  - **Azure Linux 4 guest images** for realistic tests. Those boot through UEFI (`mu_msvm`) and VMBus in OpenVMM,
    and Azure Linux already includes the Hyper-V/VMBus drivers.

Illustrative partition manifest; the format is finalized in `libhv-hvctl`:

```toml
# /etc/hv/partitions/linux1.toml
name = "linux1"
vcpus = 2
memory_mib = 2048
vp_cpus = "4-5"            # optional VP-thread pinning; pair with isolcpus for dedicated cores
[boot]
mode = "direct"            # "direct" (kernel + initrd) or "uefi" (mu_msvm)
kernel = "/var/lib/hv/images/child/vmlinuz"
initrd = "/var/lib/hv/images/child/initramfs.img"
cmdline = "console=ttyS0"
[[disk]]
path = "/var/lib/hv/images/child/disk.raw"
[[nic]]
backend = "consomme"       # OpenVMM user-mode NAT
```

---

## 5. Repository layout

```
Cargo.toml / rust-toolchain.toml   # workspace; Rust 1.100.0 (the Verus release's toolchain); none + uefi targets
xtask/                             # cargo xtask: build | verify | test | qemu <scenario> | rpms | images | openvmm | image | lint | trust-report
hvloader/                          # UEFI app (x86_64-unknown-uefi) – trusted pre-boot glue
hv/                                # hv binary (x86_64-unknown-none): entry, linker script, wiring
crates/
  hv-abi/        hv-hwspec/   hv-spec/      hv-intrinsics/  hv-boot/     hv-acpi/
  hv-mm/         hv-paging/   hv-iommu/     hv-virt/        hv-vmx/      hv-svm/ (later)
  hv-vp/         hv-guest/    hv-vlapic/    hv-partition/   hv-hypercall/ hv-smp/  hv-console/
root/  hvdrv/ (Kbuild, Rust-for-Linux plus a C shim, kernel rustc)   libhv/   hvctl/   hv-testvmm/
       hvdrv-spike/ (the r4l-module-spike module, which hvdrv/ replaces)
third_party/openvmm/               # submodule: OpenVMM fork with virt_hv
images/azurelinux/                 # kernel-hv config overlay, Image Customizer YAML (root disk, USB), child image configs
images/minimal/  images/windows/   # minimal CI child kernel + initramfs; Windows image prep docs
packaging/rpm/                     # specs: kernel-hv (with its one patch), hvdrv-kmod, hv-tools, openvmm-hv
tests/payloads/  tests/probes/  tests/scenarios/  # bare-metal test payloads; throwaway probes; QEMU scenario definitions
docker/                            # pinned Azure Linux 4 build image (RPMs, OpenVMM, image tooling)
tools/                             # setup-windows.ps1, install-verus.ps1, versions.toml
docs/                              # PLAN (this file), architecture/ (pages), threat-model, abi, verification, TRUSTED, testing,
                                   # bare-metal, dev-setup, nested-probe, r4l-notes, openvmm-integration, perf
```

**Crate roles**

| Crate | Role |
|---|---|
| `hv-abi` | Hypercall ABI and boot protocol, plain Rust (§4.8) |
| `hv-hwspec` | Trusted hardware models |
| `hv-spec` | Abstract system model, theorem statements, ABI semantics |
| `hv-intrinsics` | Trusted instruction wrappers with `external_body` specs |
| `hv-boot` | BootInfo validation; Linux boot protocol |
| `hv-acpi` | ACPI parsing; the root's ACPI view |
| `hv-mm` | Frame ownership; allocators |
| `hv-paging` | hv page tables; the EPT and NPT formats |
| `hv-iommu` | VT-d (AMD-Vi later) |
| `hv-virt` | Arch-neutral virtualization interface |
| `hv-vmx`, `hv-svm` | VMX and SVM backends |
| `hv-vp` | VP state and world switch |
| `hv-guest` | Guest page-table walker and guest-memory access |
| `hv-vlapic` | hv-resident virtual LAPIC |
| `hv-partition` | Partition lifecycle |
| `hv-hypercall` | Hypercall dispatcher |
| `hv-smp` | Locks, mailboxes, NMI kicks |
| `hv-console` | Serial, GOP, and log ring |

---

## 6. Verification strategy (maximal)

### 6.1 Layers
1. **`hv-hwspec`** (trusted models):
   - x86-64 paging (4- and 5-level) and the EPT walk, including memory-type rules;
   - VT-d root, context, and second-level tables;
   - the subset of VMX VM-entry checks that hv relies on;
   - how INVEPT, INVVPID, and IOTLB invalidation act on a ghost TLB;
   - LAPIC and IPI delivery;
   - a register-file model used for world switches.
2. **`hv-spec`:** an abstract model of partitions, VPs, frame ownership, address spaces, device domains, and
   interrupt routes. Every hypercall and exit is a state transition. It also holds the ABI semantics.
3. **Implementation crates** prove four things:
   - **refinement:** concrete table memory, read through hwspec, equals the abstract maps;
   - a **global invariant** preserved by every hypercall and exit handler;
   - **panic, overflow, and UB freedom** (`no_unwind` specs);
   - **concurrency:** VerusSync tokenized state machines and ghost atomics for locks, per-CPU mailboxes, and the
     TLB shootdown protocol.

### 6.2 Top-level theorems

| # | Theorem |
|---|---|
| T1 | Child memory isolation: no frame is reachable by two children. Child-to-child sharing is excluded, with no future support planned |
| T2 | hv integrity: no EPT or IOMMU mapping ever reaches an hv-owned frame |
| T3 | Root confinement: the root reaches only root-owned or shared frames, permitted MMIO, and the root-accessible firmware regions (ACPI tables, RMRRs); never `Hv` or `HvPool` frames |
| T4 | Unmap/TLB safety: after an unmap returns, no CPU or IOTLB can *use* a stale translation (lazy flushing through the per-CPU generation check is allowed), and no CPU uses a cached translation under a reused EPT root or VPID before it has invalidated it |
| T5 | Interrupt isolation: a VP only receives interrupts from its own partition, its VMM, or its assigned devices |
| T6 | CPU-state isolation: a partition can't observe another partition's register state across world switches |
| T7 | Hypercall functional correctness against the ABI spec |
| T8 | VM-entry validity: hv only enters guests with VMCS states that pass the modeled checks |
| T9 | Panic and UB freedom across hv |
| T10 | Child confinement: a child reaches only frames it owns or `Shared(Root, itself)` |

T1, T3, and T4 were sharpened, and T10 added, on 2026-12-01 (§2.2). T8 rests on one trusted assumption, which the
owner approved with the hardware models on 2026-12-02: the model of the VM-entry checks is sound in one direction,
so a state that passes the modeled checks passes the processor's. A VP's reset states reach T8 through hv-virt's
`real_mode` predicate: hv-vp proves it of `CreateVp`'s state and of INIT followed by SIPI, and hv-vmx turns it
into the modeled checks. Composing those facts with the state outside hv-virt's view stays in hv's trusted glue,
which `docs/composition.md` lists (2026-12-03). T6 is stated over what a child observes: from two states with the
same view for a child, its VPs' state, its address space, the CPUs that run its VPs, its devices, and the routes
to its VPs, the same step leads to states with the same view; every step that the child doesn't take part in
keeps its view; and what hv returns to the child's VMM doesn't depend on other partitions' registers. The earlier
form, equality except for other partitions' registers, can't be met: whether hv injects into another partition's
VP depends on that VP's registers, so two such runs differ in that partition's pending events, although the child
sees none of it (#994; owner, 2026-12-03). The owner reworded T4's clause on reused tags on 2026-12-22 (#2100): since
each child's VP has a VPID of its own under VMX (#2398), a VP that is created again reuses its VPID at once, and each
CPU invalidates it before that VP first runs there (§4.4).

### 6.3 Verified vs. trusted

| Verified | Trusted (listed in `docs/TRUSTED.md`) |
|---|---|
| BootInfo validation, ACPI parsing and the root's ACPI view | Assembly entry/exit and trampolines |
| Linux boot-protocol setup | Instruction wrappers (VMX, MSR, port I/O, CR, XSAVE), specified with `external_body` |
| Frame ownership and allocators; hv page tables | `hvloader` (UEFI phase) |
| EPT and NPT; VT-d | Output-only console drivers |
| Partitions and VPs; VMCS shadow and validity | The hardware models in `hv-hwspec`, and the VT-d models in `hv-iommu` |
| Exit handlers and CPUID/MSR policy | Linker layout |
| Guest page-table walker; vLAPIC; MOV decoder fallback | Root-side software (`hvdrv`, `libhv`, `hvctl`, OpenVMM): trusted by children, not verified |
| Hypercall dispatcher; SMP locks, mailboxes, shootdowns | hv's wiring between verified components, argued path by path in `docs/composition.md` |
| World-switch state model; the hv-ctl virtual device | |

hv-spec states hv's end-to-end obligation: from a model initial state, hv's execution is a run of the model's
steps, which gives T1–T5 and T10 in every state that hv reaches (#919). Each crate proves its own transitions
against the model, and hv's trusted wiring composes them: `docs/composition.md` gives the argument for each wiring
path, and `docs/theorem-coverage.md` says how far each theorem's proof reaches hv's code. Proving the composition
is beyond v0, so the wiring stays trusted (2026-12-03).

### 6.4 Policies
- No `assume`/`admit` on the main branch.
- Every `external_body` and `assume_specification` is listed in `docs/TRUSTED.md` with a justification (entry
  format: item, location, why it's trusted, how it's validated).
- `cargo xtask trust-report` diffs that list in CI.
- Every trusted-base addition is approved explicitly: routine ones by the orchestrator, and novel ones (axioms,
  library specifications, hardware models, or trusted isolation and security decisions) by the owner, who gets a
  daily digest. A widened entry is judged by what it adds (owner, 2026-12-02; `docs/TRUSTED.md` has the lists).
  While the owner is away, the SVM and AMD-only hardware models merge under the orchestrator's provisional approval
  instead, logged for the owner (§2, "SVM hardware models", 2026-12-05).
- Per-crate rlimit budgets and proof-stability checks.
- A pinned Verus release, bumped weekly through a dedicated "verus bump" PR, as VeriSMo does.

### 6.5 Verus usage notes
Checked by `verus-toolchain-spike` on 2026-12-01 against Verus `0.2026.11.29.f823b28`; `docs/verification.md` is
the source of truth.
- **Opt in per crate** with `[package.metadata.verus] verify = true` in its `Cargo.toml`. The other keys are
  hyphenated in this release: `no-vstd`, `is-vstd`, `is-core`, `is-builtin`, `is-builtin-macros`.
- **Run:** `cargo verus focus -p <crate> --check-toolchain --target x86_64-unknown-none -- --expand-errors
  --rlimit <budget>`, as `cargo xtask verify` does for each verified crate (the gate, decided on 2026-12-02).
  cargo-verus's options come first, then cargo's, then `--` and Verus's.
  - `focus` verifies the crate alone: it builds its dependencies, vstd included, without verifying them, and
    passes the Verus options to the crate only. Each verified dependency gets its own run, under its own budget.
  - `--verify-module <module>` narrows a run to one module, and `--verify-function <name>` also needs
    `--verify-only-module <module>`.
- **Set `VERUS_Z3_PATH`** to the release's Z3. Otherwise every run re-verifies vstd (minutes) and every verified
  crate.
- **How it works:** `cargo verus verify` runs `cargo check` with `RUSTC_WRAPPER=verus`; `cargo verus build` also
  compiles, in a second rustc pass. Verified crates export `.vir` files next to their `.rlib` for verified
  dependents.
- **Pipeline** (recommended by the spike and implemented; reversible): plain cargo builds and tests, with the
  ghost code erased by the `verus!` macro, and the CI gate verifies each crate on its own with `cargo verus focus`
  (owner, 2026-12-02). vstd comes from crates.io (`=0.0.0-2026-11-29-0413`) as a workspace dependency, built
  `no_std` for each target. Each crate states its budget as `[package.metadata.hv] rlimit` (default 10), instead
  of one global `--rlimit=60`.
- **Ghost-only modules** (`spec.rs`, `proofs.rs`) are declared under `#[cfg(verus_keep_ghost)]`.
  `#[cfg(verus_only)]` is only for ghost-only imports in modules that also hold executable code.
- **Edition 2024** works. Standalone `verus` runs need `--edition=2024` to match the crates (edition 2024 reserves
  `gen`, for example). vstd changes in this release: `Set` and `Map` are finite only, `Set::new` returns an
  `Option`, and `Map::new` takes a domain set.
- **Timings:** a cold verify takes about 3 minutes (vstd included), both on Windows and in the Azure Linux 4
  container; re-verifying one crate takes seconds.
- **Prior art:**
  - VeriSMo: a `no_std` Verus security module with a custom target and a small unverified `entry.s`; verification
    took about 3 minutes after a mid-2026 refresh.
  - Atmosphere (SOSP '25).
  - HyperEnclave page-table verification (ASPLOS '24).
  - COCONUT-SVSM (incremental Verus in an existing codebase).
  - Verus's own verified page-table work.

---

## 7. Toolchain and test environment

### 7.1 Windows host (native)
- rustup (MSVC host) with Rust 1.100.0 plus the `x86_64-unknown-none` and `x86_64-unknown-uefi` targets. Linking
  uses `rust-lld`.
- The Verus Windows release (`verus-<ver>-x86-win.zip`), plus the Z3 build Verus expects (normally bundled in the
  release zip) and `verusfmt`.
- QEMU for Windows (§7.4), which ships edk2 OVMF (`share\edk2-x86_64-code.fd`, `share\edk2-i386-vars.fd`).
- The Windows Hypervisor Platform optional feature (user, once, admin).
- Docker Desktop with the Linux engine.
- `tools/setup-windows.ps1` installs and checks all of this, and has a `-Check` mode.

### 7.2 Pinned versions (verified 2026-12-01; record them in `tools/versions.toml`)

| Component | Pin | Notes |
|---|---|---|
| Verus | `0.2026.11.29.f823b28` (latest release, 2026-11-30) | Assets include `x86-win`, `x86-linux`, `arm64-*`. A rolling pre-release `0.2026.12.01.c564829` also exists |
| verusfmt | **0.7.4** | The latest release; it ships Windows and Linux binaries |
| Rust for hv, hvloader, xtask, root user-space tools | **1.100.0** | `rust-toolchain.toml` at that Verus release tag; already installed locally |
| Rust for `hvdrv` and `kernel-hv` | **1.94.1** + matching `rust-src` and `bindgen-cli`; LLVM/clang 21 | From the Azure Linux 4 kernel config. Kernel and module must use the identical toolchain |
| QEMU for Windows | **11.2.0-rc0**: installer `20261201`, version 11.1.90 (`v11.2.0-rc0-12131-gc96bb3027c-dirty`), plus four files from 11.1.0 that it lacks or breaks: `SDL2.dll`, the OpenSSL 3 DLLs, and `share\edk2-i386-vars.fd`. Fallback: **11.1.0** (installer `20260811`) | Pin the first complete 11.2 installer once it ships, and drop the copied files. 11.1.0 boots OVMF only with `-cpu host,-vmx`, so xtask refuses VT-x scenarios on it (§7.4) |
| Azure Linux build container | `mcr.microsoft.com/azurelinux/core:4-2026113001` (floating tag: `:4`) | The `azurelinux/base/core` repository only has 3.0 tags |
| Azure Linux base VM image | `mcr.microsoft.com/azurelinux/catalog/minimal-os:4-2026113001` | OCI artifact used as the Image Customizer input; how to fetch it is still to be verified |
| Image Customizer | `mcr.microsoft.com/azurelinux/imagecustomizer:1.7.0-3` | Itself built on Azure Linux 3.0; whether it accepts Azure Linux 4 input is still to be verified |
| Azure Linux kernel | 6.18 LTS; exact version taken from the Azure Linux 4 repo at build time | Config at `specs/k/kernel/6.18-x86_64-azl.config` in `microsoft/azurelinux` |
| OpenVMM | `nanvix/openvmm` `hv/main` at a pinned commit (the submodule) | Rust **1.97.1**, from flowey's `flowey_lib_hvlite/src/cfg_rustup_version.rs`: OpenVMM has no `rust-toolchain.toml`. Builds also need `protobuf-compiler` and `protobuf-devel`, `PROTOC`, and `OPENSSL_NO_VENDOR=1` |

### 7.3 Linux-side builds (Docker)
- **Commands:** `cargo xtask rpms`, `cargo xtask images`, and `cargo xtask openvmm` run in `docker/`'s image,
  which is based on `mcr.microsoft.com/azurelinux/core:4-2026113001`.
- **Packages (dnf5):** rpm-build, the kernel build dependencies, clang/LLVM 21 and lld, bindgen-cli, and rustc
  1.94.1 with `rust-src`. Prefer Azure Linux packages; fall back to rustup-installed 1.94.1 with `rust-src`, plus
  `cargo install bindgen-cli --locked`. *2026-12-01:* the Azure Linux 4 repositories have them all, and the build
  image version-locks them (`docker/Dockerfile`).
- **Additional rustup toolchains:** 1.100.0 (`x86_64-unknown-linux-gnu`) for `libhv`/`hvctl`/`hv-testvmm`, and
  OpenVMM's 1.97.1 (§7.2), which builds `virt_hv` and the `libhv` it links: `libhv` builds with both
  (decided 2026-12-01).
- **Outputs:** the `kernel-hv` / `kernel-hv-devel`, `hvdrv-kmod`, `hv-tools`, and `openvmm-hv` RPMs go into a
  local repo.
- **`kernel-hv` packaging** (accepted 2026-12-02): the Azure Linux 4 kernel source RPM, pinned exactly, rebuilt
  with the config overlay into `kernel-hv` packages with a `.hv` build ID. It also applies one small,
  upstream-bound patch for the root's IOAPIC (§4.3; owner, 2026-12-02). The patch lives in
  `packaging/rpm/kernel-hv/` in `git format-patch` form, is rebased on each pinned-kernel bump, and goes upstream
  through the owner. The first release that carries it is `.hv1` (as in `6.18.64-1.1.hv1.azl4`, #697), so its
  packages upgrade the unpatched `.hv` ones.
- **Out-of-tree Rust modules** need `kernel-hv-devel` to ship the kernel's Rust build artifacts: `rust/*.rmeta`,
  `libmacros.so`, the generated bindings, and the matching `scripts/` pieces. They also need the identical rustc
  and bindgen.
  - *Verified 2026-12-02* (`r4l-module-spike`, `docs/r4l-notes.md`): `kernel-hv-devel` carries them, and a module
    builds out of tree in about 2 s. Inside the repository, `RUSTUP_TOOLCHAIN=system` keeps `rust-toolchain.toml`
    from selecting 1.100.0, because the kernel's `.rmeta` files load only in the rustc that built them.
  - **`hvdrv` is built this way** (owner, 2026-12-02), with a small C file inside the module that only wraps the
    kernel functions that are macros or inline in C, so `hvdrv` needs no change to `kernel-hv`. If a later
    `kernel-hv-devel` stops carrying usable Rust artifacts, or `hvdrv` needs a kernel symbol that isn't exported
    to modules, the build goes back to the owner.
  - **Module signing** (owner, 2026-12-02): `hvdrv` stays unsigned for now, and a later todo signs `hvdrv-kmod`
    together with `kernel-hv`, before any bare-metal boot with Secure Boot.
- **Images:** the Image Customizer runs with `docker run --rm --privileged -v <staging>:/mnt/staging:z
  mcr.microsoft.com/azurelinux/imagecustomizer:1.7.0-3 --image-file /mnt/staging/<base> --config-file
  /mnt/staging/<config>.yaml --build-dir /build --output-image-format raw --output-image-file
  /mnt/staging/out/root.raw` (or qcow2).
  - The input is the Azure Linux 4 `minimal-os` base image (pull the OCI artifact, for example with `oras pull`;
    verify the mechanism).
  - Fallback if the Image Customizer or privileged containers are a problem: `dnf5 --installroot` plus
    `mkfs.ext4 -d`.
- **Speed on Windows:** NTFS bind mounts are slow. Bind-mount sources read-only, keep kernel trees and
  `CARGO_TARGET_DIR` in named Docker volumes, and copy only the outputs to `target\images\`.

### 7.4 QEMU for Windows (WHPX)
- **Source:** Stefan Weil's installers (<https://qemu.weilnetz.de/w64/>), built from QEMU master, or a master
  build via MSYS2.
  - *2026-12-01:* the newest installer, `qemu-w64-setup-20261201.exe` (11.2.0-rc0, version 11.1.90), is
    incomplete. Its `SDL2.dll` is the sdl2-compat shim without `SDL3.dll`, two of its libraries import OpenSSL 3
    DLLs that it doesn't ship, and `share\edk2-i386-vars.fd` is missing. The pin copies those files from the
    `20260811` installer (11.1.0); `20261130` has only an empty `.sha512`.
- **11.1.0 already has** the nested-virtualization enablement and the VMX capability MSR plumbing (checked in
  `target/i386/whpx/whpx-all.c` at `v11.1.0`).
- **11.2 adds:**
  - the fix for OVMF's `IA32_FEATURE_CONTROL` write (`32452bac6d`, 2026-08-12). On 11.1.0, QEMU hands OVMF the
    value 0x5 through fw_cfg (`etc/msr_feature_control`), OVMF writes it on every CPU, and Hyper-V raises #GP
    because the MSR is already locked, so OVMF hangs in PEI whenever CPUID shows VMX;
  - WHPX processor-reset handling (`6275714a72`, 2026-08-18);
  - the VMX capability-MSR feature-word fix (`dbad633420`, 2026-09-28). It affected QEMU's CPU model and
    warnings, not what the guest reads;
  - the CPUID[0xD] dynamic-EBX fix (`b63d6420ad`, 2026-10-16), which affects XSAVE sizes;
  - fallbacks for legacy Windows hosts (`1438ae570d`, `1e682edf3f`).

  So **11.1.0 isn't acceptable with VMX visible**. It boots OVMF only with `-cpu host,-vmx`, which clears the
  CPUID VMX bit that hv's VMX discovery checks, so VT-x work needs 11.2 (§7.2).
- **When nested virtualization turns on:** QEMU sets the WHP partition property `NestedVirtualization` only if
  the in-kernel irqchip (Hyper-V's APIC) is in use and Hyper-V reports `ProcessorFeatures.Bank1.NestedVirtSupport`.
  - If setting the property fails, initialization aborts with "WHPX: Failed to enable nested virtualization,
    hr=…". A third party reported `hr=0x80370302` on a Meteor Lake laptop running Windows 11 23H2.
  - Don't set `kernel-irqchip` manually: QEMU's docs call it a debugging option, and Windows 11 defaults to the
    in-kernel APIC. The probe confirmed that nesting **requires the in-kernel APIC**: with `kernel-irqchip=off`,
    QEMU doesn't enable nesting, and reading `IA32_VMX_BASIC` raises #GP.
- **VMX capabilities:** the guest (hv) reads the VMX capability MSRs from Hyper-V, not from QEMU, so they're the
  same on 11.1.0 and 11.2.
- **Options and limitations:**
  - `-accel whpx,ssd=off` skips the BTB flush on guest entry and exit, which makes MMIO faster and mitigations
    weaker. That's fine for local tests.
  - QEMU's x86 emulator can't emulate MMX/SSE/AVX accesses to MMIO, so hv and test payloads must use scalar
    MMIO accesses.
  - `-kernel` boots a PVH ELF directly, without OVMF or hvloader: a quick path for early hv tests
    (`docs/verification.md`). QEMU's PVH option ROM still runs under its default BIOS.
- **Illustrative command** (`cargo xtask qemu` generates it; the probe fixes the exact flags):

```powershell
Import-Module .\tools\HvTools.psm1
$qemu = Get-HvToolDir qemu
& "$qemu\qemu-system-x86_64.exe" -accel whpx -machine q35 -cpu host -smp 8 -m 16G `
  -drive "if=pflash,format=raw,readonly=on,file=$qemu\share\edk2-x86_64-code.fd" `
  -drive if=pflash,format=raw,file=target\qemu\ovmf-vars.fd `
  -device intel-iommu,intremap=off `
  -drive if=none,id=esp,format=raw,file=target\qemu\esp.img -device nvme,serial=hvesp,drive=esp `
  -drive if=none,id=root,format=raw,file=target\images\root.raw -device nvme,serial=hvroot,drive=root `
  -serial file:target\qemu\hv.log -serial file:target\qemu\root.log `
  -device isa-debug-exit,iobase=0xf4,iosize=0x04 -display none -no-reboot
```

  Notes on the command:
  - QEMU isn't on `PATH`; `Get-HvToolDir` finds the pinned one (`docs/dev-setup.md`). Quote a `-drive` value
    that names a variable: PowerShell 7 doesn't expand it inside an unquoted, comma-separated argument.
  - `ovmf-vars.fd` is a per-run copy of `edk2-i386-vars.fd`.
  - `-cpu host` and `-cpu max` behave the same under WHPX, so use `host`. With QEMU before 11.2 (11.1.0), xtask
    uses `host,-vmx` and refuses the scenarios that need VT-x; under TCG, it uses `max` and refuses them too.
  - Put `-device intel-iommu` before the other PCI devices.
  - `isa-debug-exit` makes QEMU exit with code `(value << 1) | 1`, which xtask maps to pass or fail.
  - xtask builds the ESP image with the `fatfs` crate, holding `\EFI\BOOT\BOOTX64.EFI` (= hvloader), `hv.elf`,
    `hv.toml`, `vmlinuz`, and the initramfs. QEMU's vvfat (`fat:rw:`) is only a fallback.
  - Add `-s -S` for the gdbstub.

### 7.5 Nesting depth and the M0 hard gate
- The chain is Hyper-V (L0) → QEMU/WHPX running hv (L1) → partitions (L2). The root and the children are both L2.
- Hyper-V's *enlightened VMCS* (L1 is offered version 1) is an optional later speedup for running hv nested.
- **Hard gate (`nested-vmx-probe`):** before M2 starts, a throwaway probe must show the following:
  - Hyper-V reports nested virtualization support, and the VMX capability MSRs read back;
  - VMXON and a real VM entry, using EPT;
  - INVEPT and INVVPID;
  - external interrupts, NMIs, the preemption timer, and wait-for-SIPI;
  - `intel-iommu` DMA remapping;
  - guest reset;
  - a multi-vCPU L2 payload.
- If anything essential fails, set up a bare-metal Linux KVM runner and record each fallback.
- **Result (2026-12-01): GO for M2** (`docs/nested-probe.md`; the probe is reference code on the `probe/nested-vmx`
  branch). The bare-metal KVM runner isn't needed.
  - **Passed:** nested support, with readable VMX capability MSRs; VMXON; EPT with unrestricted guest; INVEPT and
    INVVPID; external-interrupt and NMI exits, including cross-CPU NMIs; MSR and I/O bitmaps; `intel-iommu` DMA
    remapping, with a blocked DMA that faults; guest reset, with the caveats below; VMCS migration between CPUs;
    4 vCPUs running L2 at once.
  - **Mandatory fallbacks under nesting:**
    - no VMX preemption timer: the root's own LAPIC timer bounds guest time instead (§4.6);
    - no wait-for-SIPI activity state, and an INIT IPI to a CPU that runs L2 is dropped: hv parks APs and
      intercepts the root's ICR writes, re-INIT included (§4.2);
    - HLT, MWAIT, and MONITOR exiting are forced on: hv hides MONITOR and MWAIT from the root's CPUID. The HLT
      activity state fails on entry, although `IA32_VMX_MISC` advertises it, so a halted root vCPU re-enters
      active past its HLT, and the root's idle loop spins through HLT exits (corrected 2026-12-02, §4.3);
    - an interrupt for a vCPU that runs the root waits for the vCPU's next exit, so a root vCPU in an exit-free
      loop, such as `idle=poll`'s, can miss its IPIs and its timer for tens of seconds. hv turns on PAUSE exiting
      for the root, since Linux's busy loops spin on PAUSE; a loop with neither PAUSE nor an exit still waits for
      its next exit (2026-12-03, §4.3, `docs/nested-probe.md`);
    - no APIC virtualization or posted interrupts; no VMCS shadowing, PML, VMFUNC, monitor trap flag, or
      PAUSE-loop exiting; no WBINVD exiting, so WBINVD can't be intercepted; no CR3-target values; and EPT
      paging structures must be write-back;
    - an L1 triple fault hangs QEMU, so hv's panic path resets explicitly (port 0xcf9, or `isa-debug-exit`), and
      xtask keeps its timeouts;
    - QEMU's DMAR lists explicit device scopes (no INCLUDE_PCI_ALL), its VT-d keeps one fault record, and
      interrupt remapping isn't available under WHPX (no split irqchip).
  - WHPX reports `PSCHANGE_MC_NO` = 1 and 2-MByte EPT pages, so children get real 2 MiB EPT leaves there (§4.5).
  - QEMU hides the hybrid P/E-core topology, so CPUID normalization (§3.3) can only be tested on bare metal.

### 7.6 TCG, CI, and AMD
- QEMU's software emulator (TCG) can't emulate VT-x.
- **CI runs the scenarios that don't need VT-x under TCG** on hosted runners, starting with `boot-smoke`
  (`ci.yml`).
- **CI's KVM lane runs the VT-x scenarios on hosted Intel runners, and the SVM ones on AMD runners, under nested
  KVM** (`kvm-lane.yml`; `docs/ci.md`, "The KVM lane"). An evaluation on 2026-12-01 found nested KVM on every hosted
  runner, but OVMF hung in about one boot in five. A probe on 2026-12-05 (#1695) traced the hangs to OVMF's writes
  to its UEFI variables: with them read-only, none of 142 boots hung. So the lane boots with read-only variables,
  and xtask refuses the scenarios that keep variables from one boot to the next (`docs/ci.md`, "KVM"). Only some
  of the jobs land on Intel (28% in the probe), so a run without an Intel job is dispatched again.
  - The scenarios that need no Linux image run on the lane since 2026-12-06 02:24 UTC. Among them, the root
    payloads' `world` case runs a child through DispatchVp under VMX, and `child-smoke` runs a test child through
    hv-vp's dispatch on every CPU, without DispatchVp's glue or XSAVE switch.
  - The image-based ones, the Linux children among them, run with the lane's phase 2. It builds the images from
    `linux-artifacts.yml`'s nightly RPMs (#1767).
  - The lane doesn't replace real hardware. Nested KVM's timings aren't a machine's, so performance numbers come
    from a host's or the bare-metal machine's runs, and so do the machine's own facts (§8.4, `baremetal-laptop`).
    The bare-metal machine's runs are deferred to v2 (2026-12-18), and a host's numbers name their nesting.
- TCG runs nested SVM with nested paging, but without next-RIP saving, decode assists, flush-by-ASID, or virtual
  NMIs (`svm-backend`'s probe, #1059 and #1060). The SVM backend does without those four, so CI can run its
  scenarios under TCG, and a manual run on AMD hardware checks TLB behavior (owner, 2026-12-03); that run is
  deferred to v2, and unverified until then (#2073).
- TCG also lacks XSAVEC and XSAVES (QEMU's `TCG_XSAVE_FEATURES`, in v8.2.2 and on master), without which hv runs no
  child through DispatchVp: it switches a child's XSAVE state with XSAVEC and XRSTOR, in the compacted format that
  the ABI's VP state uses, and switches IA32_XSS, which only CPUs with XSAVES have. So CI runs the SVM scenarios
  through `svm-child-smoke`, whose test child switches no XSAVE state, and the scenarios that run children through
  DispatchVp, through `child-linux`, run under nested SVM on the AMD development host's WHPX, with their results
  recorded (orchestrator, 2026-12-05, provisionally). The KVM lane's AMD runners, whose CPUs have both, run some of
  them too: the root payloads' child since 2026-12-17 (#2431), and Linux children since 2026-12-18 (#2555), but not
  `svm-child-payload` yet.

---

## 8. Testing strategy

### 8.1 Host tests, fuzzing, and verification
- Unit and property tests for the pure-logic crates.
- Fuzzing (`cargo-fuzz`) for ACPI parsing, ABI decoding, the guest page-table walker, and hypercall input
  handling.
- Fixtures include ACPI dumps from QEMU q35 (with `intel-iommu`) and from real hardware: the bare-metal test
  machine once it's available, and the development laptop's tables, captured on Windows with ACPICA `acpidump`
  (admin; Hyper-V may hide DMAR). Real-hardware dumps identify the machine, so the public repository gets only
  scrubbed copies (`docs/testing.md`).
- Memory-map fixtures come from QEMU until the bare-metal test machine is available. The development laptop
  gives no stand-in: under Hyper-V, Windows doesn't see the firmware's memory map (2026-12-02).
- Every verified crate must pass in CI, and `trust-report` must not grow without review.

### 8.2 QEMU scenarios
Scenarios run with `cargo xtask qemu <name>`, natively on Windows with QEMU/WHPX against Docker-built images. The
ones that don't need VT-x also run in CI under TCG, and the VT-x and SVM ones on CI's KVM lane (§7.6). A PR that
affects a VT-x scenario reports its result under "How verified", from a host with nested VT-x or from a lane run.
While development runs on a host without VT-x, the PR lists the run as owed. From 2026-12-04, an Intel host that the
owner provided ran the owed runs, until the owner stopped it on 2026-12-05; it runs VT-x scenarios again since
2026-12-20, nested. Since 2026-12-06 the KVM lane runs those that need no Linux image, and the rest with its phase 2,
and no PR waits for one (§2.2, the development-host row).
§9.1 sums up their results. Each scenario is defined in `tests/scenarios/<name>.toml`: QEMU arguments, expected
serial markers, a timeout, and an expected `isa-debug-exit` code.

| Scenario | Introduced by | Passes when |
|---|---|---|
| `boot-smoke` | `uefi-loader`, `hv-early` | hvloader starts hv; hv prints its banner and a BootInfo summary, then exits with the success code |
| `smp-smoke` | `smp-bringup` | All `-smp N` CPUs come online in hv; a mailbox + NMI-kick round trip works on every CPU |
| `vmx-root-payloads` | `root-test-payloads` | Every payload test passes on all CPUs: CPUID, MSR, port I/O, exceptions, NMI, MTRR writes, INIT/SIPI including re-INIT |
| `root-azurelinux` | `root-linux-boot` | Azure Linux 4 reaches `multi-user.target` under hv with all CPUs online; from M4 on, `hvdrv` also loads |
| `root-dma-isolation` | `root-linux-boot` | A device DMA aimed at an hv frame is blocked and reported by hv's VT-d fault handler |
| `child-payload` | `libhv-hvctl` | `hvctl` runs a flat test payload through `hv-testvmm`; it prints and exits cleanly |
| `child-linux` | `linux-child` | A minimal Linux child boots to its shell marker through OpenVMM |
| `child-linux-smp` | `linux-child` | An SMP minimal child brings up all its vCPUs |
| `child-azurelinux` | `linux-child` | An Azure Linux 4 child boots via UEFI + VMBus to `multi-user.target` |
| `children-4x` | `child-tests` | Four concurrent children run a workload to completion |
| `lifecycle-churn` | `child-tests` | Repeated create/start/stop/destroy cycles leak no frames, per the ownership table |
| `isolation-negative` | `child-tests` | Cross-partition probes, malformed hypercalls, and invalid VP state are refused, and hv stays healthy |
| `windows-server` | `windows-child` | A Windows Server 2025 child reaches login (checked via EMS/SAC on serial); nightly or manual |

### 8.3 Windows guest images
The Windows installation work is deferred to v2 (owner, 2026-12-18; #2069): no install runs before then, and the
path below stands as designed.

Decided provisionally on 2026-12-06 ([Windows images](windows-images.md)):
- The owner supplies the Windows Server 2025 evaluation ISO. It's never committed, and its SHA-256 is pinned
  locally at its first use.
- The image is installed with the fork's OpenVMM, built for Windows, on WHP, unattended and as a standard user:
  from an answer-file ISO that the repository builds, as Server Core of the Standard evaluation, with EMS/SAC on
  COM1.
- The install tries the evaluation's online activation, whose output stays in the image to be checked, and turns
  automatic updates off; the image is rebuilt before the evaluation's 180 days end
  ([Windows children](architecture/windows-child.md)).
- OpenVMM creates the disk as a fixed VHD (VHD1), which QEMU attaches to the root unchanged (a scenario's
  `[local-disk]`), so the child boots under hv with the firmware (`mu_msvm`) and VMBus devices of its install.
- The image stays outside the repository, under `%LOCALAPPDATA%\hv\images`, in about 50 GB.
- Fallback: the owner can install the image by hand in a local Hyper-V Gen2 VM, which has the same firmware and
  devices, enable EMS/SAC on COM1 as the answer file does (`bcdedit`), and convert its disk to VHD1.

### 8.4 Bare metal
- Deferred to v2 (owner, 2026-12-18; §2.2): no bare-metal iteration is authorized before then, and every physical
  check stays unverified until it runs, tracked by an issue labeled `deferred: v2` (#2053, #2071, #2072, #2073, #2095,
  #2111). A nested run, under QEMU/WHPX or on the KVM lane, never stands in for one.
- `cargo xtask image usb` builds the USB image. `docs/bare-metal.md` holds the bring-up checklist.
- Diagnostics come from the persistent crash log, the GOP console, and the log ring.

---

## 9. Milestones and todos

### 9.1 Summary (update the status column as work progresses)

Status as of 2026-12-26 06:08 UTC, checked against `main` with #3197, the Intel host's VT-x runs, nested under WHPX
(§2.2), of 2026-12-04, 2026-12-05, 2026-12-20, 2026-12-21, 2026-12-23, 2026-12-24 and 2026-12-25, an outside
contributor's nested Intel runs since 2026-12-16, and the KVM lane's runs since 2026-12-06 (§7.6).
The owner stopped the Intel host on 2026-12-05 at 15:40
UTC, and it ran VT-x scenarios again on 2026-12-20, nested: `child-azurelinux` passed there in three of three runs
(#2624, for #2070), and a sweep of the VT-x scenarios passed 25 of 26, all but `children-4x`, whose test assumed slow
children; with its test fixed, `children-4x` passed 15 of 15 there (#2626, for #2625). On 2026-12-21, a sweep of 30
scenarios passed 30 of 30 there at `main` with OpenVMM's release 13, and the same 30 passed again with its release
14, which #2703 pins (#2374). On 2026-12-23, with release 21 and stage B as its default, a sweep there passed all 63
scenarios that it ran with hv's dev build, at 6e30c85d4, and all 19 that it ran again with the release build
([results](https://github.com/nanvix/hv/issues/2031#issuecomment-7993327317)). On 2026-12-24, with release 22, all 65
scenarios that an Intel host can run passed there at 90976ecf0
([results](https://github.com/nanvix/hv/issues/2031#issuecomment-8019586650)), and on 2026-12-25, with release 23,
all 68 at 08c4f523f, 18 of them again with the release build
([results](https://github.com/nanvix/hv/issues/2031#issuecomment-8066496499)). An outside contributor's Intel host,
nested under QEMU/WHPX, ran `child-azurelinux` at
`main` of 2026-12-07, which failed (#2108), and again at `main` of 2026-12-17 and, with fast path 5, of 2026-12-18,
which failed the same way, in the child's UEFI firmware; on that host, `vmx-root-payloads` passes (#2422, #2423,
#2426), `children-4x` passes (#2459), `child-perf` gave `docs/perf.md` its first results (#2425), and VMCS option B's
A/B ran, nested (#2084). Nothing has run on bare metal: physical runs are deferred to v2 (owner, 2026-12-18), and
every physical check is unverified until then (§8.4; iteration 0 is #2053).
Since 2026-12-06 02:24 UTC, CI's KVM lane runs the VT-x scenarios on hosted Intel runners, and since 06:46 UTC it
boots the Linux images too. The Linux children run there again since 15:32 UTC, with the minimal child at 100 Hz,
non-blocking until 2026-12-21 (#2714, for #2706), or for `child-linux-smp` until 2026-12-24 (#2715, #3060), and
`child-linux-hv1`, non-blocking until 2026-12-25 (#2374, #3218), joined them on 2026-12-15;
the Azure Linux child under VMX, `child-azurelinux`, stays
off the Intel jobs' default list, though a dispatch can name it, since its firmware fails in DXE under the lane's
nesting: it outlasts OpenVMM's UEFI watchdog (#2070), or on the 8573C runners overflows its DXE stack (`docs/ci.md`).
The lane's AMD jobs run `svm-probe`, `svm-smoke` and `svm-guest` since 2026-12-06, `svm-root-smoke` and
`svm-child-smoke` since 2026-12-07, and `svm-root-payloads`, `svm-root-azurelinux` and `svm-root-dma-isolation` since
2026-12-17 (#2431, #2430, #2449), and
the Azure Linux child under SVM, `svm-child-azurelinux`, since 2026-12-18 (#2555), whose manual trial run passed it
on all five AMD jobs with hv's release build and on three with its dev build; all but the first two ran non-blocking,
and all of those have blocked since 2026-12-21 (#2704, for #2074; #2709 and #2714, for #2706) but `svm-child-smoke`,
which has since 2026-12-24 (#3060), and `svm-child-azurelinux` (#2108); since #2449 they run under a QEMU that they
build. The lane's nightly of 2026-12-19, at
20aa18387, drew one Intel runner, a Xeon 6973P-C, and five AMD ones: the Intel job passed every VMX and image
scenario, `exception-ud` (#2578) and `children-4x` among them, and each AMD job passed every SVM scenario,
`exception-ud` among them, and `svm-root-azurelinux`; `svm-child-azurelinux`, in its first nightly, passed on the
three EPYC 9V74 and 9V45 runners, and on both EPYC 7763 runners its firmware overflowed its DXE stack, as in its
manual trial with hv's dev build (`docs/ci.md`). A dispatch at the same commit failed `root-smoke` on one of its
three Intel jobs, a Xeon Platinum 8573C, at its check that an AP's DR0 to DR3 are 0 after INIT (#2193). The lane's
nightly of 2026-12-20, at 760b2d325, drew one Intel runner, a Xeon 6975P-C, and five AMD ones: the Intel job passed
every VMX and image scenario but `child-linux-hv1`, which, non-blocking, wasn't up after 1200 s, as before on that
runner model (#2374), and each AMD job passed every SVM scenario and `svm-root-azurelinux`; `svm-child-azurelinux`
passed on the four EPYC 9V74 and 9V45 runners, and on the EPYC 7763 runner its firmware overflowed its DXE stack
again. A dispatch at c4810c6c4, with the same Intel runner model, two EPYC 9V74 runners and three EPYC 7763 ones,
gave the same results, with `svm-child-azurelinux` failing on all three EPYC 7763 jobs. A dispatch at ab6edaf7a, with
the same Intel runner model, four EPYC 7763 runners and an EPYC 9V74 one, gave the same results again, with
`svm-child-azurelinux` failing on all four EPYC 7763 jobs. The lane's nightly of 2026-12-21, at 972dc70ff, the first
with OpenVMM's release 14 (#2703), drew one Intel runner, a Xeon 6975P-C, and five AMD ones: every scenario passed
on every job but `svm-child-azurelinux`, whose firmware overflowed its DXE stack on the EPYC 7763 job again; on the
Intel job, `child-linux-hv1` came up, where it hadn't on that runner model, and `child-linux-smp` slowed, its child
up only after 436 s, with an RCU stall (#2715). The nightly of 2026-12-22, at 79801a31d, passed every scenario on
every job but `svm-child-azurelinux` on its two EPYC 7763 ones, where the overflow came again. The nightly of
2026-12-23, at dea608ecf, the first with stage B as OpenVMM's default (#2907), passed every scenario on every job: 32
on each of three Xeon 6975P-C runners, and 22 on each of an EPYC 9V74 and two EPYC 9V45 ones, with no EPYC 7763 among
them. Two children were slow again there, each on one of the 6975P-C runners: the HV#1 child on two VPs in stage B
(`child-linux-smp-hv1-stageb`, now `child-linux-hv1`) was up only after 637 s, with an RCU stall (#2374), and the
child without HV#1 on two VPs in stage A (`child-linux-smp-stagea`) after 381 s (#2715). The stability run at the same
commit verified 7,450 functions under five variants, none above 70% of its budget. The nightly of 2026-12-24, at
76cea2a17, drew a Xeon 6975P-C, two Xeon Platinum 8573C, and an EPYC 7763, 9V74 and 9V45. Every scenario that blocks
passed on every job but `svm-child-events` on the 9V45: its child passed all its tests, but its last line got lost as
it powered off (#3052, fixed since by #3059). Of the others, `child-linux-apic-timer` failed on the 6975P-C (#3013,
fixed since by #3062), and `svm-child-azurelinux` and its two variants failed on the 7763 again (#2108). The stability
run at the same commit verified 7,676 functions under five variants, none above 70% of its budget. A dispatch on
2026-12-25, at 0d2bb7e6e, drew a Xeon 6973P-C, a Xeon Platinum 8573C, an EPYC 7763, two EPYC 9V74 and an EPYC 9V45.
All 70 of the Intel jobs' scenario runs passed, and 97 of the AMD jobs' 100. The three that failed were all on the
EPYC 7763, and none of the three scenarios blocks. The stability run of that day, at 5b5ceb975, verified 7,942
functions under five variants. One took more than 70% of its budget, under one of them: hv-hypercall's `diag::stats`,
at 70.8%, which #3223 took to 8.1%. The nightly of that day, at 8b221f01e, drew a Xeon 6975P-C, an EPYC 9V45, an EPYC
9V74 and three EPYC 7763. Every scenario that blocks passed on every job. The three that failed in the dispatch,
which don't block, failed on each of the 7763 ones, and passed on the others. The stability run at edf5e508c verified
8,033 functions under five variants, none above 70% of its budget. The AMD development host runs children only under
SVM, nested under WHPX (`svm-backend`).
**done** (merged, and every "Done when" item met), **in review** (the work is in open PRs), **in progress** (being
worked on), or **pending** (not started). A row that isn't done names its open issues, from the umbrella issues that
#2024 indexes.

| # | ID | Title | M | Depends on | Status |
|---|---|---|---|---|---|
| 1 | `repo-scaffold` | Scaffolding the hv repository | M0 | — | done |
| 2 | `dev-env-setup` | Setting up the Windows dev environment | M0 | — | done |
| 3 | `verus-toolchain-spike` | Validating the Verus no_std pipeline | M0 | `repo-scaffold`, `dev-env-setup` | done |
| 4 | `xtask-build-test` | Building xtask build and test tooling | M0 | `repo-scaffold` | done |
| 5 | `nested-vmx-probe` | Probing nested VMX (hard gate) | M0 | `dev-env-setup`, `xtask-build-test` | done: GO for M2 (`docs/nested-probe.md`) |
| 6 | `design-docs` | Writing architecture and threat-model docs | M0 | `repo-scaffold` | in progress: merged, and the architecture pages took 2026-12-06's later merges on 2026-12-15 (#2391, #2392, #2393); the owner's review of the architecture and the threat model goes on in batches (#2099), and so does that of T1 to T10's statements (#2100); the docs record the decisions of 2026-12-22 (#2798), and those of 2026-12-26, by which the owner approved what #2892, #3031, #3035, #3046, #3063, #3122, #3123, #3153, #3158, #3182, #3183 and #3245 asked of him (#3197, #3278). Since 2026-12-17 20:01 UTC, `docs/theorem-coverage.md`'s T9 open items describe the nightly margin check (#2509, for #2417), the docs say that a timer floor doesn't stop a UEFI child's DXE stack overflow (#2532, for #2433), and they record that physical validation and the Windows install are deferred to v2 (#2567, for #2564). Open under #2033: the owner's #2099 |
| 7 | `spec-model` | Defining hardware and abstract specs | M0 | `verus-toolchain-spike`, `design-docs` | in progress: T6 is proven for the model and T8 for hv, and hv's end-to-end obligation is stated (`docs/theorem-coverage.md`, `docs/composition.md`, refreshed against `main` on 2026-12-15: #2379, #2380, #2381, #2382, #2383); #883 merged, and the owner's review of T1–T10 is outstanding (#2100). Since 2026-12-17 10:40 UTC, the run loop's glue obligations for T4 are stated (#2435, for #2233), and T4's running clause lays the VPs that the dispatches run over the table's view and takes a dispatch's exit at its park (#2466, #2471, for #2438); the guests' writes come from the hardware models over a trace (#2458, for #2384), and VT-d's model blocks requests with PASID in legacy mode (#2456, for #2395). The proof margins #2411 and #2451 closed (#2464, #2463), and so did the small fixes #2079, #2080 and #2081 (#2476, #2481, #2479). The nightly's margin check (#2450) flagged #2483, #2484 and #2485, and the `vps` module's dependence on Z3 seeds outside the nightly's five is #2487. Since 2026-12-17 17:31 UTC, T6's open list in `docs/theorem-coverage.md` records that which calls fail with InsufficientMemory is argued, not proven, and why it stays so (#2504, for #2235); the proof margins #2483, #2484 and #2485 closed (#2491, #2498, #2497), and so did the small fixes #2215 and #2234 (#2494, #2502). Since 2026-12-17 20:01 UTC, a model of the tags under which each CPU caches guest-linear translations proves that a dispatch drops the VP's tag wherever its binding finds the VP stale (#2514, for #2386); each entry within a run is asserted to use the VP's tag, and the setters of a VP's registers, its XSAVE state and its activity (`vps::regs::set` for every register but hv's own PIC origin, `xsave::set_state` and `regs::activate`) provably clear its last CPU, while the VP port's other writes reach no paging state, and keep it, though that the binding's rule is the right one stays argued, for the reasons that `docs/theorem-coverage.md` records (#2607, #2609, for #2602); the bytes that hv stores in the hypercall page and the reference TSC page are proven (#2515, #2522, for #2388), and the VP port's writers of those pages require the frame that their caller checked (#2548, for #2370); the VP port's dirty-side stop is proven unreachable, and gone (#2520, #2523, #2529, for #2293); the root's CR0 writes that hv applies provably leave states that pass the entry checks wherever the completed instruction's state does, so T8's open item narrows to completing the root's instructions (#2528, #2533, #2569, #2574, for #2389); T4's `system_ok` at the run loop's start is about the state that boot's record describes, one of hv-spec's initial states (#2531, #2535, for #2390); hv-spec's SMT clause constrains only the CPUs that run guests, so an initial state exists with parked SMT siblings (#2525, for #2521); hv refuses to start when a CPU with the root's role stays offline (#2542, for #2540); and hv-vmx's restore, behind an unsupported exit, puts back everything that a run may change (#2538, for #2446). The proof margins #2264, #2487 and #2524 closed (#2506, #2526, #2530), and so did the small fixes #2394, #2421 and #2472 (#2510, #2511, #2539). The DMA side of T2 and T4 is proven at every table write of a hide or a reveal, on VT-d and on AMD-Vi, and for DMA that an IOMMU admitted and hasn't completed, which between calls writes none of hv's RAM (#2571, #2572, #2817, #2826, #2833, for #2387). Z3 checks `vps::regs::write_xmm` in an instance of its own, so the share of its rlimit that it takes no longer moves under changes that don't touch it, as it did while it shared the `vps::regs` module's Z3 state (#2614, for #2611). The single-step VP calls stated other CPUs' runs from hv's state after a call to the model's, the reverse of T7's last step: their contracts now say how the components' state after a call lags the model's, such runs provably reverse, and `lemma_t7` states T7's last step outright for every call (#2640, #2645, for #2629). T6's observed-exit lemmas are split by kind of exit, call and step, which brings each under half of rlimit 10 (#2697, #2698, #2699, for #2691). DispatchVp's run and its exit are the model's step, and its per-CPU refusal set is the model's, given the premises that #2784 and #2820 track, and the word of hv's DispatchVp glue on what hv reads of the host for the exits that take steps of their own (#2730, #2738, #2742, #2747, #2752, #2756, #2760, #2764, #2766, #2768, #2769, #2773, #2778, #2781, for #2231), and a stage A VP's return after an entry that ran nothing is the model's `Yield` too, right after the plan's `Inject`, on T5's links in the glue (for #2783). The steps between a child's flush and its completion keep its CPU and VP but for the VP's registers and pending events, from hv-spec's step relation (#2786, #2790, for #2775). A child's flush states why its wait for each target ended, and its own steps keep a stage B VP's events, which narrows #2789's premises to their part across CPUs, argued in `docs/composition.md` (for #2789). The backends' report of a delivery that an exit cut short is proven, and DispatchVp's run no longer takes it as a premise (#2776, #2777, #2779, #2780, #2840, for #2770). For T6's handled exits, hv-spec defines the effect of every exit of a child that hv handles (#2791, #2793, #2795, #2973), and what hv does at its MSR and CR accesses, at its XSETBV and at its exceptions is proven to be that (#2889, #2923, #2947, #2951, #2981, #2991, #2996, #3003, #3005, #3006, #3007, for #2232), from the report of the exit that each backend leaves (#3008, #3010, #3012, for #2787). The exits of a child that hv's glue still handled itself are verified code in hv-vp now (#2998). For T7, the registers that hv leaves after an exit that takes hv-spec steps of its own, which hv-spec states on the same helpers, are proven to be the steps', from what the child's run ensures (#2792, #2797, #2811, #2822, #2897, #2911, #2926, for #2774), and so are the premises that this took, but for the glue's word and the end of a stage B flush (#2939, #2942, #2944, #2946, for #2938). T3 names all four of AMD's CPUID override registers, and two more bits of HWCR (#2821, for #2810); `docs/TRUSTED.md` states the premise behind VT-d's CLFLUSH order on processors that aren't Intel's (#2800, for #2565); and three proofs have margin again (#2861, #2891, #2908, for #2834, #2864 and #2898), as have two that the APIC timer's count had made dearer (#2993), seven more no longer depend on the seed (#2937, #2941, #2948, for #2932 and #2945), and eleven more in hv-vp, hv-vmx, hv-svm and hv-hypercall have margin again (#3160, #3164, #3207, #3232, and #3223, for #3220). On 2026-12-24, every item that `docs/theorem-coverage.md` counts as proved was checked against its statement (#3038, #3039, #3040, #3049, for #3018). Where hv does the right thing but no contract said so, #3020 adds the contract, and the page says what each one proves. What #3020's finished issues prove, the page's overview counts as proved: for T1, where hv's reads of a child's memory land (#3029); for T2, that hv takes every IOMMU and every reserved region that the firmware's tables list (#3023, #3047), that its check of the DMAR passes only where that lists each of the processor's own VT-d units that has a device there (#3122), that the takeover of a VT-d unit turns off the protected memory regions that firmware may have left on (#3035), and that hv starts the root only once every processor that the MADT marks as enabled runs hv (#3107); for T3, that the root's dispatcher makes only the accesses that the policies pass (#3022), none of them a write of the MSRs of Remote Action Requests (#3182), that by hv-hwspec's models, the processor exits where a block's intercepts and filter say (#3024, #3082, #3084), a child at each access to a port (#3178), and that under SVM, each VMRUN whose guest runs is with the controls that hv gave the guest's block, but for the event that it injects (#3026); for T3, T6 and T8, that each entry of a guest is with its CPU's mitigations and its block's own controls, under SVM as the block is at the VMRUN (#3025); for T4, that each entry uses up its CPU's latest check of what it caches, that a child's VP enters on the child's own tables, and only while the child has it (#3021), that the machine's invariant holds through each hold of the partition table's lock while other CPUs run children (#3054), and through any write that misses every table, whoever makes it (#3153), that hv's flushes reach SVM's ASIDs and every stale VP, and that under AMD-Vi, a drain follows a reveal (#3035); for T5, that under SVM, hv tracks an injected event and the blocking of NMIs as hv-hwspec's model says (#3037), that an IPI does to each of its receivers what the model says, given that its sender runs in the model's state then (#3135), that a VP's run gives back the NMI and the interrupts that an exit displaces, but for a PIC vector where the VMM left another one in the run page (#3034, #3030), and that a stage A VP's run takes the event that it injects fresh from the VP's slot in one write, by which no other leaves, and which finds none there that the VP can take and that goes first (#3030, #3293); for T6, who has to switch each register on hv's list of those that a child reaches (#3028), that all along a dispatch, a child runs on its own registers, the ones that hv-spec's VP has, and the root finds its own again after it, but for a few registers and hv's bits of CR0 and CR4, and under one premise, which the page names (#3026), which exits hv-svm's run takes back into the guest without a report, and with which guest (#3167), that hv-svm, and hv-vp at a child's access to its xAPIC page, decode the bytes that they fetched at the guest's RIP after the exit (#3287, #3304), and that under SVM, a guest's next entry finds nothing in the TLB from before hv changed its paging registers, where hv has to flush for that (#3209); for T6 to T8, that the exit that hv handles is the one that the processor reported (#3027), under VMX with the guest state that hv's VMREADs gave (#3169); for T7, that hv-spec goes along with a child's whole run, one step after the other, under premises that the lemma names (#3034), that it allows the exits that hv forwards or serves itself, but for a few that the page names, given what hv's glue told the run, and, for a call, that the VP waits for no flush already (#2820), that a HLT, and an entry that hv's checks refuse, leave the VP as the model's do, and that the outcome that DispatchVp has for the root is the one of hv-spec's return, wherever hv-spec has one (#3031), and Stats' counts and the length of its output, the DMA fault drain, the directory's words, which windows an entry opens for the VMM, and that a run tells hv's glue of each entry, exit and NMI (#3036), and that it looks before each entry for what has to end it (#3213); and for T8, that an entry of a child leaves it as active as it was, or active (#3034). T4's trusted rows on the caches speak of the time while no CPU holds the partition table's lock, too, and say that the CPUs' caches start empty (#3179), and one says what changes memory then (#3153). For that, hv refuses to start where firmware left on a feature with which an Intel processor writes memory by itself (#3158). Two things that hv can't prove count there as trusted, on the firmware's word, without which hv starts only under a development-only override: that no SMI handler reaches hv's memory for the root (#3121), and that no software moves the PM1 ports (#3085). The second is provisional, since the owner may still choose the other way: #3141, which would have kept the root from the registers of Intel's chipsets that move them. It's closed without merging: where the firmware keeps its word, all that it adds is a check for a second range of these ports that the firmware left on, and no nested run can check what it takes of the chipsets. DispatchVp's return keeps R8 now, too (#3228, for #3031): that's trusted glue, which the root payloads check. Partly done: for T6, hv-vmx's switch of CR2 and the debug registers is proved (#3017); and for T7, DispatchVp's checks, and that its call is hv-spec's (#3032), and the pages that hv reads and writes (#3033). For T2, hv makes the root's accesses to the SMI command port itself, while every CPU that runs hv has its registers in memory (#3199, part of #3123), and drops the root's SMI IPIs (#3224, for #3217). So at a command of the root's, the firmware's SMI handler finds no general-purpose register of hv's but the stack pointers, which rests on trusted glue, and on what the threat model assumes of the handler. T1, T2, T3, T4, T5, and T10 hold at every boundary of a VM instruction, too, in hv-intrinsics' model of the hardware (`State::inv`): each VM instruction's wrapper requires that they hold and that the instruction keeps them, and takes the memory that the hardware owns for the instruction (`Receipt`, `Claim`), and hv executes them only through an atomic invariant around the hardware's token, which meets that, given premises that `docs/TRUSTED.md` names, among them that hv's steps between its VM instructions keep the invariant (#2295 and #3320, for #2196). Open under #2033: the owner's #2100; the proof gap #2788, and #2820, which waits for the owner's answer; and #3017, whose last question waits for it, too. Open under #3020: #3032, #3033 and #3292; #3123, whose last part would let a driver of the root's pass the firmware's SMI handler its parameters in registers; and #3146, which waits for bare metal |
| 8 | `ci-pipeline` | Setting up CI pipelines | M0 | `xtask-build-test`, `verus-toolchain-spike` | done |
| 9 | `azurelinux-images` | Building Azure Linux root and child images | M0 | `dev-env-setup` | done |
| 10 | `r4l-module-spike` | Spiking the Rust-for-Linux module | M0 | `azurelinux-images`, `repo-scaffold` | done |
| 11 | `openvmm-backend-spike` | Spiking the OpenVMM virt_hv backend | M0 | `repo-scaffold`, `design-docs` | done |
| 12 | `uefi-loader` | Building the hvloader UEFI app | M1 | `xtask-build-test` | done |
| 13 | `hv-early` | Bringing up hv entry and consoles | M1 | `uefi-loader`, `spec-model` | done |
| 14 | `frame-ownership` | Verifying frame ownership and allocators | M1 | `spec-model` | done |
| 15 | `acpi-parse` | Verifying ACPI parsing | M1 | `verus-toolchain-spike` | done |
| 16 | `smp-bringup` | Bringing up SMP, timers and locks | M1 | `hv-early`, `acpi-parse`, `frame-ownership` | done |
| 17 | `virt-arch-abstraction` | Defining the virtualization arch abstraction | M2 | `spec-model`, `nested-vmx-probe` | done: hv's verified layers use hv-virt's traits, with hv-vmx as their instance; the mock backend passes, and the spec hooks verify. M8's one set of nested types in hv-virt is done too |
| 18 | `vmx-enable` | Enabling VMX on all CPUs | M2 | `smp-bringup`, `virt-arch-abstraction` | done |
| 19 | `ept-manager` | Verifying the EPT manager | M2 | `frame-ownership`, `spec-model` | done |
| 20 | `root-vmx` | Virtualizing the root context | M2 | `vmx-enable`, `ept-manager` | done: the root stack merged, with #758's MTRR arm on 2026-12-04; on the Intel host every CPU runs the root (`root-smoke`), and `vmx-root-payloads` passes. M8's AMD side of the root's policies, and its identity NPT, merged on 2026-12-05 (#1511, #1513, #1523) |
| 21 | `root-test-payloads` | Testing the root context with payloads | M2 | `root-vmx` | done: `vmx-root-payloads` passes on every CPU on the Intel host, 0 failed, and so does `vmx-root-payloads-smt` |
| 22 | `linux-direct-boot` | Booting root Linux directly | M3 | `root-vmx`, `azurelinux-images` | done: hv boots Azure Linux as the root (#742, #848), with the load-address, initrd, e820 and SMP tests; `root-azurelinux` passes on the Intel host |
| 23 | `acpi-root-view` | Building the root ACPI view | M3 | `acpi-parse`, `frame-ownership` | done: the construction verifies, and `root-azurelinux`'s checks pass on the Intel host: no DMAR, no bad ACPI checksum, and the ACPI tables reserved. M8's SVM intercepts merged on 2026-12-05 (#1518) |
| 24 | `vtd-iommu` | Verifying the VT-d IOMMU driver | M3 | `acpi-parse`, `ept-manager` | done: the driver verifies, and on the Intel host VT-d runs with the root's identity domain, a DMA at hv's frame faults and is logged, and the takeover path runs under QEMU (the `vtd-*` scenarios); #1475 and #1516 add checks |
| 25 | `root-linux-boot` | Validating Azure Linux root boot | M3 | `linux-direct-boot`, `acpi-root-view`, `vtd-iommu`, `root-test-payloads` | done: on the Intel host, `root-azurelinux`, with CPU offline and online, and `root-dma-isolation` pass, and so do reboot, poweroff and a triple fault (2026-12-05). M3's exit criteria are met |
| 26 | `hv-abi-v0` | Defining hypercall ABI v0 | M4 | `design-docs`, `spec-model`, `openvmm-backend-spike` | done |
| 27 | `guest-pt-walker` | Verifying the guest page-table walker | M4 | `spec-model`, `ept-manager` | done |
| 28 | `hypercall-core` | Implementing the verified hypercall core | M4 | `hv-abi-v0`, `root-linux-boot`, `ept-manager`, `guest-pt-walker` | done: #749 merged (2026-12-04): every v0 root hypercall but `DispatchVp`, verified, and `vmx-root-payloads` exercises them from the root, its negative cases included, on the Intel host |
| 29 | `world-switch` | Implementing the root-dispatched world switch | M4 | `hypercall-core` | done: `DispatchVp`'s chain merged (#774 to #1283, 2026-12-05). On the Intel host, `child-smoke` (physical interrupts reach the root, and a #DB delivery loop doesn't keep the CPU), `child-payload` and `map-stress` (a VP moving between CPUs) pass. T7's stage-3 proofs followed (#1233, #1510, #1529) |
| 30 | `hvdrv-module` | Writing the hvdrv Rust-for-Linux module | M4 | `hypercall-core`, `world-switch`, `r4l-module-spike` | done: `hvdrv-kmod` autoloads in the root image, the child runs use its ioctls, and its run-loop stress test (interrupt storms, reschedule IPIs, signals and CPU hotplug) passes on the Intel host |
| 31 | `libhv-hvctl` | Building libhv, hvctl and the test VMM | M4 | `hvdrv-module`, `hv-abi-v0` | done: `child-payload` passes on the Intel host, with `hvctl` managing an `hv-testvmm` child through its lifecycle. M4's exit criteria are met |
| 32 | `openvmm-virt-hv` | Adding the OpenVMM virt_hv backend | M5 | `libhv-hvctl`, `openvmm-backend-spike` | done: OpenVMM with `virt_hv`, from nanvix/openvmm's `hv/main` (#1240's pin), boots the minimal Linux child to its shell marker under hv on the Intel host, and `openvmm-hv` is in the root image |
| 33 | `linux-child` | Booting Linux child partitions | M5 | `openvmm-virt-hv` | done: `child-linux`, `child-linux-smp` and `child-azurelinux` passed on the Intel host, and so did `child-linux-concurrent`, three children at once; `child-azurelinux` passed with its synthetic-timer floor at 0 too. On the KVM lane, `child-linux`, `child-linux-smp` and `child-linux-concurrent` pass, with the minimal child at 100 Hz (#1934), as on the Intel jobs of its nightlies of 2026-12-19, 2026-12-20 and 2026-12-21, and all have blocked since 2026-12-21 (#2714, for #2706) but `child-linux-smp`, which has since 2026-12-24 (#3060): in the last, on a 6975P-C runner, its child was up only after 436 s, with an RCU stall (#2715); under KVM, their minimal children's waits are now 600 s, half what they were (#2473, for #2077), and the three passed with them on the lane's Intel job at that PR's head. But `child-azurelinux` fails on an outside contributor's Intel host, nested under WHPX: twice at `main` of 2026-12-07, and again at 771377267 and f1878c89e on 2026-12-17, where the child's UEFI firmware overflows its DXE stack as its timer ticks nest, and a synthetic-timer floor of 50 ms or 1000 ms only delays the failure (#2108). At 3e635544a on 2026-12-18 it failed the same way there in four of four runs, though hv answered the firmware's MTRR reads itself through fast path 5: in an instrumented run, a timer tick took about 21 ms under that nesting, against its 10 ms period (#2108). Under SVM on the AMD development host, nested under WHPX, the child boots with hv answering its firmware's MTRR reads (fast path 5, #2550, for #2457), beside a Verus job too, in two of four such runs: in another, the child triple-faulted before its firmware's hand-off, unlogged and of unknown cause, which #2108 tracks, and in the last, hv stopped on one of the root's own exits, a stop of a kind that the platform below hv is shown to cause, which stays unclassified (#2591, for #2551; #2589) ([performance](perf.md#results)); on the KVM lane's Intel jobs it still fails in DXE, its stack overflowing on 8573C runners and its watchdog firing on 6975P-C and 6973P-C ones (runs 50305183506 and 50310218826, #2093). On the Intel host, nested under WHPX, it passed at 6ff776876 in three of three runs on 2026-12-20, with the timer floor retired, as `main` runs it, and no page fault: its firmware reported a successful boot about 7.5 s after OpenVMM started, and the child was ready about 19 s after the driver started it (#2624, for #2070), so the three scenarios of its "Done when" pass. `cargo xtask images --rpms` takes a downloaded `linux-artifacts` folder as it is, since it copies the RPMs into a repository of its own (#2554, for #2549). Follow-ups open under #2031: #2108, and the conditional #2093 and #2094 |
| 34 | `child-tests` | Testing Linux children and isolation | M5 | `linux-child` | done: on the Intel host, `lifecycle-churn` (no frame leaks), `child-triple-fault` and `map-stress` pass, and on an outside contributor's Intel host, nested under WHPX, `children-4x`, four minimal children that each power off on their own while all four run, passes (#2459, for #2396). On the KVM lane, `isolation-probes`, `map-stress`, `lifecycle-churn`, `child-triple-fault` and `hvdrv-stress` pass, and so do `root-reboot-children` without persistent variables (#1906), `child-restart` (#1981) and `child-tests-stick`, blocking since 2026-12-21 (#2704, for #2074), as on the Intel jobs of its nightlies of 2026-12-19, 2026-12-20 and 2026-12-21; in its nightly of 2026-12-18, `isolation-probes` failed on one Xeon Platinum 8573C runner, where its `map-payload` partition read a stale translation (#2322); a KVM selftest reproduces such stale nested EPT translations without hv, on the lane's runners whose KVM runs under Hyper-V, for a report upstream, and `kvm-ept-repro.yml` runs it on demand (#2616, #2617, part of #2322). `map-stress`'s occasional stale reads on one runner model come from below hv (#2321), a racing map no longer makes a nested page fault report a false `GPA_INTERCEPT` (#2325), and the root payloads' `world` case checks a child's PKRU across dispatches (#2377). The root payloads also check a child's TSC offset with an in-guest RDTSC (#2422) and its write and execute GPA intercepts (#2423), and the `world` case retries the migration's interrupted dispatches, which WHPX's nesting brings (#2426): `vmx-root-payloads` passes with them on an outside contributor's Intel host, nested under WHPX. hv-iommu's host tests poll several VT-d fault records (#2420), and the lane's AMD jobs build a QEMU whose AMD IOMMU `svm-root-dma-isolation` needs (#2449). The bare-metal stick runs four child tests as its runner's tests (#1882), and `root-reboot-children` across its own reboot (#1968), whose run on the test machine is deferred to v2, and unverified until then (#2071). `children-4x` joined the lane, non-blocking until its first clean day, passed on the three Intel jobs of its nightly of 2026-12-18 and on the ones of 2026-12-19's, 2026-12-20's and 2026-12-21's, and has blocked since 2026-12-21 (#2714, for #2706). On the Intel host, nested under WHPX, where its minimal children power off within about 1.4 s, `children-4x` failed 8 of 14 runs at 6ff776876, on its test's assumptions that the children are slow, not on hv: with their console drained before they power off, a 5 s hold before their marker, and the driver reading the journal's lines whole, it passed 15 of 15 there (#2626, for #2625). root-smoke runs the root's LMSW exit (#2475, for #2078), and names its failed check and that check's CPU on COM2 (#2493, part of #2193); on one 8573C job of a dispatch at 20aa18387, the check that it named was that an AP's DR0 to DR3 are 0 after INIT, which #2193 records. `docs/ci.md` records that the check has failed only on the lane's 8573C runners, and that its values come from below hv, from a layer that isn't known: on the Intel host it passed in 100 of 100 runs nested under WHPX and in 180 of 180 under KVM nested on Hyper-V. The check stays strict (#2632, part of #2193; #2649, for #2648). CI's apt installs retry when a package can't be found (#2501, for #2222). `virt-hv.yml` checks the crates that select the hv backend (#2682, for #2671), and runs the tests of `virt`, `virt_support_apic` and `membacking` (#2694, for #2680). OpenVMM's release 14, which #2703 pins (part of #2374), posts a stage A child's held tick when only RFLAGS.IF or an interrupt shadow holds it back (nanvix/openvmm#193), with tests of the post with a halted VP and with an auto-EOI interrupt (nanvix/openvmm#200, for #2702): in the lane's nightly of 2026-12-21, the first with it, `child-linux-hv1` came up on a 6975P-C runner, where it hadn't before, and `child-linux-smp` slowed there, with an RCU stall (#2715). Since 2026-12-17 20:01 UTC, `map-stress` names its stale writes (#2503, for #2324); the root payloads translate through a PML4E with bit 8 set (#2507, for #2327), check a second VP's index and a moved reference TSC page (#2508, for #2366) and that TranslateGva honours a VP's PKRU (#2513, for #2378), and drive their children through one shared module (#2516, #2517, #2518, #2519, for #2365); a host test that reaches the VP port's stop panics rather than hangs (#2512, for #2291); `ci.yml`'s `checks` job runs `vendor-refusal` under TCG (#2534, for #2443); the Intel jobs skip root-smoke's CR0.CD marker, since KVM's nested VMX reloads L1's CR0 at each exit that it emulates (#2544, for #2541); and the child scenarios' relay joins a child's console line that the journal split, and only such a line (#2559, #2568, for #2557 and #2566). A merge that changes what the Linux artifacts carry now rebuilds them (#2765, for #2763). A nightly fuzz target, and tests in CI, check hv's MOV decoder against an independent disassembler (#2829, for #2824). A run on Actions compares a branch's proof margins with its base's (#2870, #2871, for #2853). `child-linux`'s driver, which most Linux children share, logs hv's exits by reason when one of them fails (#2975, for #2108). A child runs each instruction that hv answers itself, and the root payloads check what it got and whether it reached hv (#3001, for #3000). `child-snapshots` saves children while an INIT, a SIPI or an interrupt waits for their CPUs (#2999, for #2980). A test child waits before it powers off, so that its last line isn't lost (#3059, for #3052), and `child-linux-apic-timer` judges a child's timer by the child's own clock and ticks (#3016, #3062, for #3013). `child-linux-snapshot`'s children keep their kernel's warnings off the console, so that none lands in a line that the driver needs (#3127, for #3124). The root payloads have an SMI handler of their own, which changes the registers of the CPU that called it, or of another one, as a firmware's may, and CI runs it without hv, for the baseline (`smi-native`, #3176, part of #3123). Under hv, on both vendors, they give it commands, and what it changes reaches no register that hv or the root goes on with (`svm-root-smi`, `vmx-root-smi`, #3199). QEMU raises a machine check while a child runs whose own CR4.MCE is clear, and hv has to stop with its report (`child-machine-check` and its SVM twin, #3222, for #3183). In `child-smoke`, hv gives up the exit of a kick's NMI once, and has to shut the VP down and take the kick all the same (#3273, for #3249). The scenarios that were new on 2026-12-21 to 2026-12-24 block, but for three that wait for #2108 and #2715, and `too-many-cpus`, which is on #3221's list, as every newer one is (#3060, for #2734; #3218, for #3014). `child-linux-hv1` blocks, too (#3218). Follow-ups open under #2031: #2193, #2322, #2374, #2715 and #3221, and the conditional #3002 |
| 35 | `vlapic-hv` | Verifying the hv-resident vLAPIC | M6 | `child-tests` | in progress: hv-vlapic's verified core started early, and the owner approved its six hardware models (2026-12-03). Stage B, hv keeping the children's APICs, is designed (#1815, #1819) and landing in steps: hv-abi's encodings (#1837); the vLAPIC's APIC state, its restore and its mode changes (#1847, #1854, #1875, #1892); the verified MOV decoder (#1965); a VP's APIC side behind its slot's lock (#1953, #1987), with its pending events, the deliveries to it and the run's plan from it (S6: #2004, #2005, #2006, #2007, #2008, #2009, #2010, #2011); the pieces that serve a stage B VP's vLAPIC accesses, its APIC MSRs and CR8 among them (#1957, #1995, #2020, #2021), and route its HLT (#1933); injection and the timer (S9, #2034), halts (S10, #2036), IPIs and kicks (S11, #2043), INIT and SIPI (S12, #2046), and the VP calls for its APIC (S13, #2048, and S13c, #2159); in hv-spec, stage B's routing exclusions (S5b, #2038), the fixed and NMI IPIs and AssertInterrupt (S2b-3b, #2041), AssertVirtualInterrupt's exact receivers (S2b-3c, #2045), and SetVpState's clearing of the latched INIT and SIPI (#2042); and libhv's and hvdrv's calls, halts, wakes and timer (#1840, #1851, #1860). A stage B VP's pending redelivery keeps its PIC origin through the VP registers, hv-vp's record view, the VP port and libhv's fake (#2102: #2412, #2413, #2414, #2415, #2416, #2418, #2419). The fixes listed for before S15 are on main too (#2180, #2185, #2195, #2260, #2276, #2278, #2294), and so was #2440, which made a misused `check_clean` fail verification (#2289), until the VP port's dirty-side stop was proven unreachable and `check_clean` went with it (#2529, for #2293); a dispatch's `HeldBus` can no longer outlive its claim on the slot (#2575, for #2301); `docs/architecture/vlapic.md` records that hv's vLAPIC serves IA32_TSC_DEADLINE even where a VP's CPUID.01H:ECX[24] is clear (#2468, for #2076), and that the fork's `virt_hv` kept stage A by default until S18d, as `docs/architecture/openvmm.md` did (#2642, for #2639). S14, stage B's AssertInterrupt and AssertVirtualInterrupt, is done (#2049): a finalized partition's VP-addressed AssertInterrupt reaches the addressed VP's APIC side under one hold of its slot (#2298); for a finalized partition's AssertVirtualInterrupt, the VP port scans the child's VPs in ascending index, holding each once in its slot with the port's mark and seal, up to the first that takes a lowest-priority interrupt (#2583, #2586, #2587), each hold observes the request as hv-spec's step at that VP does (#2595), and the whole scan is proven to be a run of hv-spec's call over the child's VPs (#2608), which the finalized port's call ensures (#2618); each hold now refreshes its VP's view, mark, cached deadline and CR8 from the side that it left (#2621, #2622), and the scan is proven to be hv-spec's execution of the call, with T7's last step, other CPUs' runs to the refreshed views, stated for the dispatcher (#2623). S14's four setup items are done too: in setup, a stage B VP's AssertInterrupt and AssertVirtualInterrupt act on the claimed record's APIC side, whose pending events are the VP's, and its APIC state is read and set there (#2244, #2246, #2250, #2257, #2270). The dispatcher hands the VP calls to a routine of their own, out of its simple calls, whose contract takes T7's form, with the receivers' holds of a finalized AssertVirtualInterrupt (#2627, #2628); the table has its 0303h method, which returns the scan's wake set and holds (#2643), and hv-hypercall decodes 0303h and hands it to the VP calls, whose dispatcher in hv-partition routes it to that method, whose holds T7's proof takes (#2644, for #2049). S14's remaining docs items, T6's clause for a finalized 0303h's return and `docs/composition.md`'s text on it, moved to S15c (#2635). hvdrv's `HVCALL` passes 0303h through to hv, and wakes the VPs that the call's output names, so a VMM can reach the call (S16c, #2656, for #2065). S15, stage B's glue and enablement, is done (#2050), in S15a to S15g (#2633 to #2638, #2685): a stage B dispatch's plan, halt and latch holds write its timer's expiry as hv-spec's `Step::Expire` on the VP's model, and the plan hold's take is `Step::Inject` (S15a: #2647, #2654, #2657); its vLAPIC accesses and take-backs are hv-spec's `Exit::Apic` and `Untake` (S15b: #2664, #2665); DispatchVp's checks are apart from the vLAPIC, the CR8 read comes after the run's holds, and the composition's remaining obligations are stated (S15c: #2672, #2679, #2683); the root payloads' `stage_b` case runs a stage B child, its kicks across CPUs included (S15d: #2666, #2667, #2668); CreatePartition's stage B flag reaches the partition table, which takes the platform's stage at boot (S15e: #2658, #2659); and SetVpCpuid takes the TSC-deadline bit in a stage B partition (S15g: #2689). So is the 0303h pass-through above, which S15 needed (#2065). The dispatcher's refusal of the stage B flag on a platform without stage B is tested, and the fuzz harness names that check (#2670, for #2669). hv runs stage B partitions since S15f (#2638), as its discovery leaf reports: a child runs in stage A unless its VMM picks stage B, as OpenVMM does by default since S18d (#2052, nanvix/openvmm#207), and scenarios of their own keep stage A covered (#2874, #2875). S20, the stage B scenarios, is done (#2051), in S20a to S20h (#2673 to #2678, #2687, #2688): OpenVMM's hv backend takes a child's stage per VM (S20a: nanvix/openvmm#198), which the fork's pin brings (S20b: #2684); the minimal child checks that it runs in stage B (S20c: #2681); `child-linux-hv1-stageb` runs the HV#1 child in stage B under VT-x (S20d: #2693), and `svm-child-linux-hv1-stageb` under SVM (S20e: #2695); and `child-azurelinux-stageb` and `svm-child-azurelinux-stageb` run the Azure Linux child in stage B (S20g: #2696), whose local APIC OpenVMM starts in x2APIC mode since the pin of nanvix/openvmm#199 (#2690, for #2686). They fail at once on an hv that doesn't report stage B, which hv reports since S15f; three of them, `child-linux-hv1-stageb`, `svm-child-linux-hv1-stageb` and `svm-child-azurelinux-stageb`, joined the KVM lane's lists with S20f (#2678), non-blocking, and `child-azurelinux-stageb` stays dispatch-only there, as `child-azurelinux` does; and in S20h, `child-linux-stageb` and `child-linux-smp-stageb` run the Linux child without HV#1 in stage B on one VP and on two, through the xAPIC page that hv serves (S22, #2066: #2726, #2733, #2736, #2744, #2748, #2749, #2750, #2759, #2761), and `child-linux-smp-hv1-stageb` runs the HV#1 child on two, in `child-linux-hv1-stageb`'s place on the lane, now that OpenVMM has hv hold a stage B child's APs until their SIPIs (nanvix/openvmm#202, for #2692), each with an SVM twin (#2767, #2841, for #2688). Since stage B is OpenVMM's default, the plain scenarios have taken over the children and the checks of all of these `-stageb` scenarios, which are gone (#2912). Of the accesses to the xAPIC page that hv leaves to OpenVMM, it answers a read within one register with hv's value, and drops the others with a warning (nanvix/openvmm#201 and nanvix/openvmm#208, for #2757 and #2883). The partition table's fuzz targets run stage B platforms too (#2710, for #2708), and the interrupt ports' answers vary within their contract (#2713, for #2712). The owner answered nanvix/openvmm#193's two questions about the stage A events that hv holds from the run page on 2026-12-22: the VMM gets registers that read and write them, so that none survives its INIT or restore (#2700), and hv holds a fixed one back while CR8 is at or above its class, as it does now, which tests check on both backends (#2807, #2849, for #2701). GetVpRegisters and SetVpRegisters take the registers (#2835, #2836, #2843, #2844, #2845, #2851, #2852, #2854, #2855), the root payloads' `held` case drops and restores what hv holds with them, on both backends (#2888), and OpenVMM drops it at an INIT and a restore, saves it in a snapshot, and asks for it at a HLT (nanvix/openvmm#213, nanvix/openvmm#215). In stage B, the two calls also take the INIT and the SIPI that wait for a VP's next dispatch (#2957, #2958, #2959, #2960), which OpenVMM's snapshots lost until nanvix/openvmm#214 (for #2806): since its pin (#2966), 207 snapshots of a child that restarts its second VP without end lost none. The owner approved both ABI texts on 2026-12-23. A scenario on both vendors saves two running Linux children, one in each stage, and restores them (`child-linux-snapshot`, #2982, part of #2980). OpenVMM refuses to restore a snapshot from the other stage (nanvix/openvmm#203, for #2804), and one of a stage A child keeps its APIC timer's count and the INIT, SIPI or NMI that waits for a VP (nanvix/openvmm#206 for #2869, and nanvix/openvmm#209). `svm-root-payloads` with stage B on, under WHPX on an AMD host, waits for such a host (#2711). hv-ctl, the device through which hv interrupts the root, has its contract (#1813) and its verified model, from the configuration space to the root's accesses and the raises (#1903, #1909, #1924, #1947, #1956, #1967, #1971); it keeps its PCI IDs for now, and the owner arranges an assigned device ID before the first release (owner, 2026-12-22, #2097). H5 is done (#2067): the root's ACPI view can describe hv-ctl, with hv-ctl's SSDT (#2721), the root's MCFG with the device's allocation on a segment that the firmware's MCFG leaves free (#2722), both listed in the root tables (#2729), from the frames that `linux::prepare` passes it (#2732); H6 is done (#2068): hv emulates the root's accesses to the device and sends its messages as IPIs (#2739, #2740, #2741, #2743), and the root's ACPI view presents it. H7 is done too (#2613): hvdrv binds the device and maps its BAR0 (#2758), gives each root CPU one of its MSI-X vectors, whose interrupts `hvctl-raise` checks (#2762), and wakes entry k's sleepers on CPU k (#2772); hv raises no entry outside that test yet. The device's bridge grants the root PCIe control through its `_OSC`, without which the root's Linux gave up ASPM on every device (#2819, for #2809). APICv with posted interrupts (#2403) and AVIC (#2404) come after the verified fallback. libhv's fake hv checks 0303h's request before the partition's stage, as hv does, so a malformed 0303h on a stage A partition gets INVALID_PARAMETER there too (#2662, for #2660). The root payloads' `stage_b` case also sends INIT to a VP that runs on another CPU (#2828, for #2799), and has a TLB flush kick one (#2856, for #2837); a timer wake of a halted VP costs one entry and one exit less (#2857, for #2832); and scenarios check the VMM's NMIs in both stages, and level-triggered EOIs (#2862, #2877, for #2805). A UEFI child runs with its APICs in xAPIC mode too (#2934, for #2918), and `child-linux` and `child-linux-smp`, with their SVM twins, fail if OpenVMM drops an access to the xAPIC page (#2940). A stage B child's APIC timer also has its one-shot and periodic modes (#2803), which count at the frequency that the VMM sets for the partition (`APIC_FREQUENCY`): the clock (#2863), the hardware model and the ABI, which the owner approved on 2026-12-23 (#2949, #2989), the vLAPIC's count and its place in the proofs (#2954, #2955, #2956, #2962, #2967 to #2971, #2976 to #2979, #2983 to #2988), and the feature bit (#2990). OpenVMM sets 200 MHz since release 23 (nanvix/openvmm#217, #2994). The root payloads check both modes on both vendors, a restore of a running count included (#2992), and `child-linux-apic-timer` and its SVM twin run Linux children in each (#2995). A VP's run goes on after a kick, without the return to the root, unless something that waits there needs one, or it's the second kick in a row (#2950, with its tests, the entry gate's model, and the measurement, #2899, #2909, #2910, for #2892). And where a stage B VP's deadlines come at a steady pace, hvdrv arms its timer for the next one before hv asks, so that each tick takes one dispatch less (#3130, #3145, for #3063). Open under #2025: #2404; #2403, which waits for the owner's answer; the owner's #2097; and the conditional #2086, #2711, #2827 and #2838 |
| 36 | `perf-hardening` | Optimizing performance and hardening | M6 | `child-tests` | in progress: fuzzing runs nightly, with targets since 2026-12-06 for the TLFS call path (#1946), hv-ctl's configuration space, MSI-X table and device routing, the vLAPIC's APIC state (#1913, #1921, #1926, #1964, #1986), and hv-iommu's take of the IVRS (#1988); hv-ctl's configuration-space target starts from a seed corpus (#2482, for #2083); the first exit-latency baseline ran on the Intel host (2026-12-05), and `docs/perf.md` records its first results, from `child-perf` nested under QEMU/WHPX on an outside contributor's Intel host (#2425); a set on bare metal is deferred to v2 (#2053). VMCS option B's skips hold, but on the Intel host, nested under WHPX on an Intel client, where its VMCS accesses were cheap, B was slower, so its stack was parked; refreshed onto main, it ran nested A/Bs on the KVM lane's Intel jobs and on an outside contributor's Intel host, nested under QEMU/WHPX, where `child-perf`'s exit and call medians were about 18% to 24% lower, nested. On 2026-12-20 the Intel host ran the A/B again, nested, and there the whole stack was slower: `cpuid` by about 16%, and the round trips through the VMM by about 6% to 7% (#2084). Its effect on bare metal is unmeasured, and deferred to v2 (#2053), so on 2026-12-21 the owner closed its PRs without merging them, and deferred the option to that measurement (#2084); option A was closed after it failed the owner's gate, with `cpuid` 55% slower than after B. A child's round trip to the root under nesting is in `docs/perf.md`'s known costs (#1867), and so is a child's start, whose fix 2, an INVEPT of the flushed partition's EPT alone, merged (#2375) and gave no gain beyond the noise on the KVM lane (#2376). For stage B, a halted VP that doesn't wake skips the switch of its state (#2486, for #2116), and hvdrv arms no timer for a deadline that has passed (#2488, for #2104), which saves about half an exit per tick of a stage B child under QEMU/WHPX (`docs/perf.md`). Under VMX, each child's VP has a VPID of its own, and a dispatch invalidates it only where the VP's translations on the CPU may not be its own and current (#2577, #2581, #2582, for #2398); CreateVp's contract names the VP's tag and its new record's empty last CPU (#2588), and a VP provably keeps its slot's tag for its life (#2593, for #2584); each entry within a run is asserted to use that tag, and the setters of a VP's registers, its XSAVE state and its activity (`vps::regs::set` for every register but hv's own PIC origin, `xsave::set_state` and `regs::activate`) provably clear its last CPU, while the VP port's other writes, such as those of the TSC, the partition's page MSRs and a finalized stage B VP's APIC registers, reach no paging state, and keep it, though that the flush rule is the right one stays argued (#2607, #2609, for #2602); the saving on bare metal, and the check that the narrowed rule is enough there, are deferred to v2, unverified (#2111). The root's ENCLS, and a child's, is set to exit at every leaf wherever the processor allows ENCLS exiting, and hv answers each exit with #UD (#2579, #2580, for #2400; #3196, for #3194); its check on a processor that offers the control is physical, deferred to v2, unverified (#2111). Under VMX, a dispatch switches only the MSRs of a child's state whose values differ from the root's, but for LSTAR and CSTAR, which it always writes; under SVM, the VMCB takes the SYSCALL MSRs and KernelGsBase at each dispatch, and only TSC_AUX and IA32_XSS are compared. Either way, a dispatch skips XSETBV where XCR0 already holds the value (#2536, for #2407). Under SVM, hv keeps its own CR0.CD clear whatever the root writes (#2499, for #2141), and under VMX it logs an unsupported root exit's fields before it resets the platform (#2560, for #2558). The SMT opt-in is done (#2399): with `hv.toml`'s `smt` key set, which is off by default, every hardware thread runs a root vCPU (#2594, #2599), and the root's Linux core scheduling keeps two partitions' VPs off one core, since each VMM has a cookie of its own (#2597); every child's MONITOR and MWAIT exit (#2606); and scenarios with SMT on run under WHPX and on the KVM lane (#2601, #2605). hvdrv holds every VMM to that: while a core has two threads online, it runs a VP only under a cookie that no other partition has, and it runs none while Linux doesn't pair a core's threads (#2812, #2814, #2815, #2816, for #2723 and #2735). hv needs no STIBP against a core's other thread, since the IBRS that it runs with covers it, and the threat model says what SMT leaves open (#2846, for #2724); and hv's log says why it can't tell a core's threads apart (#2813, for #2728). On 2026-12-22 the owner decided that hv refuses to start on a CPU that's known to lack a fix that it needs, and it does (#2830, #2831, #2868, #2876, #2886, for #2794), Intel's fix against Gather Data Sampling among them (#2885, part of #2879). A child on AMD's processors sees what leaf 8000_0021H says of them, and the facts that older ones don't report (#2878, #2922, for #2847 and #2872), and RDSEED stays hidden on the models that may get it wrong (#2873, for #2839). hv's physical-address width leaves out every bit in which memory encryption puts a key ID, through which the root could have reached hv's memory (#2902, for #2900). Where hv gives up a child's exit that was an NMI's or a machine check's, hv's NMI handler now takes the NMI, and the machine check stops hv (#3193, for #3184). And hv keeps CR4.MCE set while a child runs, whatever the child writes, so that a machine check that hits it reaches hv, which reports it and stops (#3210, #3215, #3222, for #3183). hv's console keeps the screen's text in RAM, and never loads from the framebuffer, where each load has to wait for the device on a real machine (#3203, for #3190). With 4 CPUs, nested under WHPX, the root starts about 130 to 160 ms earlier for it ([results](https://github.com/nanvix/hv/issues/2031#issuecomment-8066496499)). That console is verified now, but for the store itself: it stores only on the screen, and what it stores is its text (#3212, #3204). And hv writes each record of its log back to memory before the screen draws it, so that a slow graphics device can't cost the next boot that record (#3206). Still to come: lazy VMCLEAR, whose physical timings are deferred to v2 (#2397); and the benchmarks against KVM, deferred to v2 (#2401). hv refuses to start where the firmware would leave something undriven, unwatched or unlocked: an IVRS with an IOMMU that hv doesn't read (#3065) or a block of a type that it doesn't know (#3094, for #3047); no FADT, a second FADT, DMAR or IVRS, or on AMD a second MCFG (#3104); a PM1 register, an SMI command port or a sleep control register that hv can't police, since it polices each one that the FADT names (#3100, #3091, for #3046); a processor that stays outside hv, or that the platform can turn on later (#3128, #3142, for #3107); a firmware that doesn't promise in its WSMT that its SMI handlers reach no memory of hv's for the root (#3139, #3140, for #3121), and that no software moves the PM1 ports (#3139, for #3085 too, since #3155); a DMAR that leaves out one of the processor's own VT-d units (#3157, #3172, #3187, for #3122); an Intel processor on which firmware left on a feature that writes memory by itself, such as Processor Trace (#3177, for #3158); and a chipset on which the root could put SMIs off (#3214, part of #3123). Open under #2030: #2084, #2397 and #2401; #2879 and #2881, which wait for the owner's answer; and the conditional #2725, #2890 and #3011 |
| 37 | `crash-diagnostics` | Adding crash diagnostics | M6 | `root-linux-boot` | done: the persistent log, the panic screen and the watchdog pass on the Intel host (`crash-reboot`, `watchdog-hang`), and `hvctl log` reads hv's log ring since #749. hv's fatal-report marker merged (#1486), and `exception-mc` checks the machine-check report of option A's policy. `root-reboot-children`, which reads hv's log after a reboot, passes on the KVM lane (#1906), and runs on the bare-metal stick across its own reboot (#1968), whose run on the test machine is deferred to v2, and unverified until then (#2071) |
| 38 | `baremetal-laptop` | Running hv on bare metal | M6 | `child-tests`, `crash-diagnostics` | in progress: the self-running stick's first cut merged (`docs/bare-metal.md`, "Unattended runs": the formats, the probe, the runner, the report and the replay), with the watchdog's evidence (#1763, #1785, #1843), the machine's record (#1806, #1824), and tests that run again after a reboot (#1963, #1966). Nothing has run on bare metal yet: physical runs are deferred to v2 (owner, 2026-12-18), and no iteration is authorized before then, so iteration 0 (#2053), hvloader's knowledge of the test machine's TCO watchdog (#2072), the checks that nesting can't make (#2111), whether the test machine's firmware keeps its promise on the PM1 ports (#3156), which registers place the VT-d units of an 11th-generation laptop's Thunderbolt ports (#3191), and whether hv's crash log keeps a record that a crash or a reset cuts short (#3205) are unverified until then. The owner decided on 2026-12-18 that the stick's self-update stays off, so no one signs its manifests (#2098), and that v0 stays limited to supported client host bridges, without Intel's server-class ones (#2110). The root's CPUID hides the Intel features whose MSRs hv refuses the root, and lists only the performance counters that hv serves (#2929, #2933, for #2893). The root may freeze its counters in SMM and its branch records on a counter's overflow, where every CPU takes those bits (#2943, for #2927). Where the processor has 1 GiB pages and the firmware left PAT entry 3 as UC, hvloader's page tables stay small however far the firmware's memory map reaches (#2965), and hv leaves out what that map lists past its frame table's end, unless it's memory (#2972, both for #2963). Open under #2032: #2071, #2072, #2073, #2111, #2823, #2880, #3156, #3191, #3205, the owner's #2053, and the conditional #2095, #2096 and #2961 |
| 39 | `hyperv-enlightenments` | Supporting Hyper-V enlightenments | M7 | `linux-child`, `vlapic-hv` | in progress: step 1, forwarding the synthetic MSRs and hypercalls to OpenVMM's `hv1`, is in hv and the fork. Step 2's ABI is confirmed (#1117). hv decodes, checks and returns a child's TLFS calls (#1927, #1935, #1946), and has fast path 0, the hypercall page, with the discovery leaf 4000_0006h and `SetMsrPolicy`'s fast-path MSRs (#1962, #1969, #1991); the discovery leaf's check passes on the KVM lane, and so does the page's end-to-end case on main (#1994), with the fork's #UD check and opt-in for the page pinned (#2156). hv has fast paths 3 and 4, the VP index and reference time, with the reference TSC page's register and their end-to-end case (#2058), and proves that both pages go to the frames that their MSRs name (#2341). The fork opts its HV#1 children into them (#2059): `child-linux-hv1` and, under SVM, `svm-child-linux-hv1` run them, on the KVM lane too (#2371, #2373, #2914). hv has fast path 1, the remote flush, and discovery reports it (#2500, for #2346): each child VP's stale mark, which DispatchVp clears with a flush before its entry (#2448); the kick and the wait (#2453); the calls, which hv-vp decodes, with the Ex forms' sparse VP sets, and which the run serves where the partition's hypercall policy lists them, with hv's glue reading their XMM registers and input (#2462, #2470, #2474, #2478); and the policy, which the partition stores and FinalizePartition checks (#2490), and which the VP directory publishes to the run. The fork opts its HV#1 children into it, and recommends them the flush hypercalls, and `child-linux-hv1` checks that the kernel takes them (#2546, for #2369). hv has fast path 5, the MTRRs, and discovery reports it (#2460, #2477, #2527, #2543): the run answers a child's MTRRs, `IA32_MTRRCAP` and `SYSCFG` where its VMM opts in, through the child's MSR policy, so a UEFI child's firmware takes no MTRR or SYSCFG exit to the VMM: on the AMD development host, nested under WHPX, its exits to the VMM fall by about 84% and it hands off to Linux in about half the time, though its ticks still nest (#2550, for #2457). The fork opts every child into it where discovery reports it, with the HV#1 interface or without (#2547), and the root payloads' `child_mtrr` case runs a child with it under hv (#2545). The synthetic cluster IPI (#2385) waits for all of stage B (#2025). The fast paths for the APIC's synthetic MSRs and the VP assist page (#2405) and for the SynIC and the synthetic timers (#2406) are designed (#2720, #2731), and on 2026-12-22 the owner decided to build them, once the current proof work on T6 and T7 is done; he ratifies their ABI additions once Linux and Azure Linux children pass with them on both vendors. hv measures the TSC's rate where CPUID doesn't give its crystal's (#2896, for #2894). Open under #2028: #2385, #2405 and #2406 |
| 40 | `windows-child` | Booting Windows Server 2025 children | M7 | `hyperv-enlightenments`, `child-tests` | in progress: the image path is decided provisionally (§8.3, 2026-12-06): the answer file and its ISO (#1951), the pinned OpenVMM built for Windows (#1973), the unattended install on WHP (#1976), a scenario's `[local-disk]` (#1978) and the `windows-server` scenario's plumbing (#1980) merged, and `hvctl` restarts a partition on its guest's reset where its manifest asks (#1952); `virt-hv.yml` checks OpenVMM's Windows build (#1990), blocking since 2026-12-21 (#2705, for #2085). The install, and the boot under hv, are deferred to v2 (owner, 2026-12-18; #2069). Open under #2029: #2069 |
| 41 | `svm-backend` | Adding the AMD-V/SVM backend | M8 | `virt-arch-abstraction` | in progress: part 0, the probe of nested SVM with NPT on QEMU TCG (#1059, #1060), and the design (#1329) are done, `hv-ept` is generic, and hv-virt has one set of nested types. hv enables SVM on every CPU at boot (`svm-smoke`, #1411), and runs a guest through VMRUN on every CPU (`svm-guest`, #1485). The SVM hardware models merge in stack order under the orchestrator's provisional approval, two other lines checking each, AMD-Vi's among them; #1472 merged (2026-12-06), and AMD's TOP_MEM2 default (#1540) moved into an SVM-only model, on the provisional route. T4's cache model and the ASID pool's proofs merged. On 2026-12-06 the VMCB's view (#1446, #1460) and VMRUN's entry checks (#1577, #1579) merged, and so did the exit layer, which decodes the exits and completes or reports intercepted instructions, control-register, port I/O and MSR accesses, and VMMCALL (#1615, #1618, #1619, #1626, #1627, #1628, #1629, #1655, #1656, #1657, #1662, #1663), with the events at each entry (#1630, #1636, #1658). AMD-Vi's bring-up verifies (#1861, #1870), and the root runs over AMD-Vi in production (#2120, #2121, #2122, #2124), on QEMU's AMD IOMMU under TCG too (`amdvi-boot`, #1920, #1949, #2137); its run-time methods merged (#1985). The run's settling (#1718), each CPU's SVM processor for the root (#1832), and the children (#1923, #1958) merged. The mitigations gate landed: hv-vp proves AMD's mitigations against model 11 (#1878, #1879, #1890, #1910), and a build without test-root ran the root under SVM through the `svm-root` switch (#2044), which went when every build began to pick SVM on AMD's and Hygon's processors and VMX on Intel's (#2439). Since then, AMD-Vi's isolation is proven through hides, reveals and drains (#1997, #2001, #2002, #2003), over its models of the MSI window, the address translation range and PASID-tagged requests (#1993, #2000), and through an IOMMU port generic over the vendor (#2012, #2013, #2014, #2015, #2016, #2017), whose relations come from each vendor's verified model (#2337, #2338); hv reads each AMD IOMMU's event log, and logs the DMA that the IOMMU refused (#2330, #2331, #2332, #2333, #2334); hv keeps the enabled MMIO regions of an AMD IOMMU's virtualized IOMMU from the root (#2427, #2428, #2429), and the IOMMU bring-ups' hand-off to the root's identity domain is a verified contract (#2445). The first child under SVM runs in CI under TCG, blocking since 2026-12-21 (#2709, for #2706), and on the KVM lane's AMD jobs, blocking since 2026-12-24 (`svm-child-smoke`, #2018, #2019, #3060); since 2026-12-17 those jobs also run `svm-root-payloads` (#2431), the Linux root under SVM, `svm-root-azurelinux`, since its CPUID view hides TSC-deadline and TSC_ADJUST (#2430), and `svm-root-dma-isolation`, under a QEMU that they build (#2449), all three blocking since 2026-12-21 (#2709, #2714, for #2706), and the lane's nightlies of 2026-12-17, 2026-12-18, 2026-12-19, 2026-12-20 and 2026-12-21 passed all three on each of their AMD jobs, six, three, five, five and then five. A Linux root boots under SVM through hv's loader (#2127), with its MTRRs off (#2140) and under WHPX's nested SVM (#2148), and the scenarios that run children through DispatchVp, `svm-root-payloads`, `svm-child-payload` and `svm-child-linux`, pass under WHPX on the AMD development host, with their results recorded (#2150, #2151, #2153, #2154), and the Azure Linux child, a UEFI HV#1 child, boots there too, with hv answering its firmware's MTRR reads, in two of four runs beside a Verus job as well (one ended in a triple fault of unknown cause, which #2108 tracks, and one when hv stopped, #2551), where its DXE stack had overflowed in #2372's runs (#2550, for #2372). `svm-child-azurelinux` now runs that child under WHPX, and checks hv's hypercall page, with VMMCALL, and VMBus's hypercalls, which hv forwards to OpenVMM (#2552, for #2157), and since 2026-12-18 on the KVM lane's AMD jobs too (#2555, for #2553), non-blocking because its firmware's DXE stack overflowed there with hv's dev build on one runner model in the manual trial run before it joined; in its first nightly, of 2026-12-19, it passed on the three EPYC 9V74 and 9V45 jobs, and on both EPYC 7763 jobs that overflow came again, as it did on the one EPYC 7763 job of the nightly of 2026-12-20, whose four EPYC 9V74 and 9V45 jobs it passed; a dispatch at ab6edaf7a failed it on all four of its EPYC 7763 jobs and passed it on its EPYC 9V74 one, and the nightly of 2026-12-21 passed it on its four EPYC 9V74 and 9V45 jobs, and on its EPYC 7763 job the overflow came again. hv's stops in the loaded runs under WHPX are of a kind that the platform below hv is shown to cause: with the AMD host's CPUs saturated, it showed hv a page's contents as other bytes for a moment, hv's own read-only text among them, then the right ones through the same translation (#2576). hv now logs what the run knew of an unsupported root exit, with both of its fetches' reads (#2556, #2585), and its exception report reads the bytes at RIP twice (#2578, for #2570); with them, ten loaded runs, under a lighter load than the stops', had no stop (#2591, for #2551). The four earlier stops stay unclassified (#2589), and a reproducer without hv is #2590: its probe, a small L1 that isn't hv, boots on every vCPU, under WHPX or TCG, and checks L1's text against a copy, word by word, until its run's time is up (#2641, #2646, part of #2590); it reports L1's exceptions, tests itself, runs an L2 under SVM with nested paging, and reads L2's data pages and walks the NPT too (#2650, #2651, #2652, #2653), and `ci.yml` runs it under TCG, blocking since 2026-12-23 (#2919). The BTF read-back (#2022), `svm-guest`'s report of WHPX's lost IA32_SPEC_CTRL values (#2106), the root's IA32_DEBUGCTL write order (#2326) and AMD's reserved bit 8 in hv-guest's walk (#2328) merged too, and so did the set calls' acceptance of STAR's bits 31:0 under SVM, as DispatchVp's (#2432). Since 2026-12-17 10:40 UTC, AMD-Vi's COMPLETION_WAIT data starts again once it's used up (#2465, for #1783), `amdvi-boot` observes that hv drops the root's writes to the AMD IOMMU's configuration space (#2489, for #2138), and `lemma_agrees_submap` sits next to hv-paging's `agrees` (#2480, for #2082); hv's own single step provably leaves a VP's IA32_DEBUGCTL as it was (#2469, for #2075), and a child's memory types under NPT are stated from APM's tables (#2492, for #2139), with the NPT's bare-metal comparison as a lemma (#2481). Since 2026-12-17 20:01 UTC, no CPU starts VMX where hv picked SVM (#2537, for #2444); the nested-SVM probe found that QEMU's TCG and KVM's nested SVM run a guest whose CR3 sets bit 32 outside long mode, and that Hyper-V's refuses it; hv-hwspec's model keeps its conservative reading, which refuses such a state, so T8 takes CR3 below 4 GiB there as a premise, which the owner ratified on 2026-12-22 (#2100), and the processors' own answer is deferred to v2, unverified (#2573, for #2563; #2073); and `VtdMem::write`'s CLFLUSH order is claimed on Intel's processors only, AMD-Vi relying on its coherent reads and AMD64's store order instead (#2562, for #2561). That QEMU's `amd-iommu`, from 10.2 on, translates a device's DMA only after INVALIDATE_DEVTAB_ENTRY for it, not after hv's INVALIDATE_IOMMU_ALL, has a reproducer without hv, `tests/probes/amdvi-devtab/repro.py`, for the upstream report that #2329 waits for (#2615, part of #2329). On AMD's processors, hv's mitigations keep crediting IBPB only from AMD's own enumeration, as the owner decided on 2026-12-18, a decision to reopen if hosts that also report Intel's leaf-7 bit become common (#2090). M8 stays on the critical path: on the AMD development host, SVM is how hv runs children. Its "Done when" still needs the manual run on AMD hardware, for TLB behavior and the mitigations, which is deferred to v2 and unverified until then (#2073). The root's CPUID view hides the AMD features that hv won't let the root use, and tests compare it with the MSR table and with EFER's bits (#2858, for #2848); whether it should list what it shows instead is the owner's question (#2866). Each CPU sets VM_CR.DIS_A20M, which keeps A20 masking off where the processor takes it (#2904, for #2903). hv starts on processors with more than 48 address bits, and uses the 48 that an NPT maps (#2953, for #2901): hv-hwspec says what a guest's access past them may do (#2905); a child's nested fault with a reserved bit that hv's own tables don't explain goes to its VMM, instead of resetting the machine (#2916, #2925), as hv-spec and the ABI say too (#2952); and hv runs no root with memory encryption on, and shows the root no more address bits than its NPT maps (#2930), so that the root's MTRR masks stop there too (#2931). Every VMCB keeps the exception intercepts of vectors 2 and 9 clear, whose effect the APM leaves undefined (#3093, for #3082). hv restarts an AMD IOMMU's event log with the control register as hv wrote it, not as a device of the root's may have answered hv's read (#3152, for #3149). hv no longer has each of the root's SMIs exit first: SMM takes them in the root's context, as under VMX (#3170, part of #3123). A pending breakpoint that DR7 doesn't enable is gone with the VP's next entry, as under VMX (#3192, for #3171). A guest's MOV to CR0 that changes WP gets its TLB flush wherever hv completes it, too (#3226, for #3209). And DispatchVp refuses a VP that hv-svm can't enter, one with a debug exception pending in an interrupt shadow that an entry would deliver, instead of shutting it down (#3277, #3278, for #3245). Open under #2026: #2590; #2866, which waits for the owner's answer; and the conditional #2087, #2088, #2089, #2090 and #2589; under #2027: #2329 and #2867, and the conditional #2091 and #2092 |

### 9.2 Milestone goals and exit criteria
Every component lands with its proofs ("verified by default"). There is no separate verification phase.

| Milestone | Exit criteria |
|---|---|
| **M0** Foundations and de-risking | The environment is reproducible with `setup-windows.ps1`; the Verus `no_std` pipeline is proven; the nested-VT-x gate is passed (or a fallback runner is in place); the Azure Linux root disk boots in plain QEMU/WHPX with `kernel-hv` (`CONFIG_RUST=y`); the Rust-for-Linux spike module loads; the OpenVMM spike delivered ABI requirements; CI is green |
| **M1** Bare-metal bring-up | hv boots under QEMU/WHPX through hvloader on all CPUs, with consoles, a verified ownership table, and verified ACPI parsing; `boot-smoke` and `smp-smoke` are green |
| **M2** VMX core and root context | Every CPU runs a root context in VMX non-root mode with the identity EPT; `vmx-root-payloads` is green |
| **M3** Azure Linux root | Azure Linux 4 boots under hv to `multi-user.target` with VT-d active; `root-azurelinux` and `root-dma-isolation` are green |
| **M4** Root interface | `hvdrv` and `hvctl` run a test-payload child; `child-payload` is green |
| **M5** Linux children | Several SMP Linux children, including Azure Linux guests, run concurrently; all child scenarios are green |
| **M6** Performance, hv-resident interrupts, bare metal | The vLAPIC runs inside hv; there's a performance baseline and crash diagnostics; hv runs on the bare-metal test machine with a Linux child, which is deferred to v2 and unverified until then (#2053) |
| **M7** Windows Server 2025 | A Windows Server 2025 child boots under hv; `windows-server` is green. The install and the boot are deferred to v2 (#2069) |
| **M8** AMD | The SVM backend passes the scenarios through `child-linux`: through `svm-child-smoke` under QEMU TCG in CI, and the ones that run children through DispatchVp under nested SVM on the AMD development host; a manual run on AMD hardware checks TLB behavior, which is deferred to v2 and unverified until then (#2073) |

### 9.3 Critical path and parallel tracks
**Critical path:**
`repo-scaffold` → `xtask-build-test` → `uefi-loader` → `hv-early` → `smp-bringup` → `vmx-enable` → `root-vmx` →
`linux-direct-boot` → `root-linux-boot` → `hypercall-core` → `world-switch` → `hvdrv-module` → `libhv-hvctl` →
`openvmm-virt-hv` → `linux-child` → `child-tests` → `vlapic-hv` → `hyperv-enlightenments` → `windows-child`.

The owner stopped the Intel host on 2026-12-05, and from then development ran children only under SVM, so
`svm-backend` (M8) went on the critical path, and stays there: on the AMD development host, nested SVM under WHPX is
how hv runs children, and in CI what TCG can run (§7.6). VT-x children are validated in CI on the KVM lane's Intel
runners, once its phase 2 lands (§7.6). That covers `child-tests`' `isolation-probes` rerun, and every later todo's
VT-x runs. Since 2026-12-20 the Intel host runs VT-x scenarios again, nested under WHPX (§9.1).
`root-reboot-children` goes to bare metal, which is deferred to v2 (#2071).

**Parallel tracks** (suitable for separate sessions or agents):
- **Verification foundations:** `verus-toolchain-spike` → `spec-model` → `frame-ownership`, `acpi-parse`,
  `ept-manager`, `guest-pt-walker`, `acpi-root-view`, `vtd-iommu`. This track joins the critical path at
  `hv-early`, which needs `spec-model`.
- **Linux images:** `azurelinux-images` → `r4l-module-spike`.
- **VMM:** `openvmm-backend-spike` → `hv-abi-v0`.
- **Gate:** `nested-vmx-probe`. Do it early: it de-risks the whole development environment.
- **CI:** `ci-pipeline`.
- **AMD (M8):** `svm-backend`, on the AMD development host (owner, 2026-12-04), is on the critical path. With no
  Intel host, SVM became how hv runs children there (orchestrator, 2026-12-05), while VT-x children run on the KVM
  lane (orchestrator, 2026-12-06), and since 2026-12-20 on the Intel host again, nested.

### 9.4 Todo details

Each todo lists its dependencies, the work, and its exit criteria ("Done when"). The global definition of done in
§0.5 applies to all of them.

#### M0 — Foundations and de-risking

#### `repo-scaffold` — Scaffolding the hv repository
- **Depends on:** none
- **Work:**
  - Create the git repo: a Cargo workspace (edition 2024) with the layout from
    §5.
  - Add an MIT `LICENSE`, a `README.md`, and a `.gitignore` (`target/`, images, ISOs).
  - Add a `.gitattributes` that forces LF for shell scripts, Kbuild files, RPM specs, YAML, and Dockerfiles.
  - Add a `rust-toolchain.toml` pinned to 1.100.0, with the targets `x86_64-unknown-none` and
    `x86_64-unknown-uefi` and the components rustfmt, clippy, and llvm-tools.
  - Add a `.cargo/config.toml` with an `xtask` alias and `rust-lld` for the bare-metal targets.
  - Add clippy and rustfmt config, `tools/versions.toml` (§7.2), and `docs/PLAN.md` (this file).
  - Leave a placeholder for the `third_party/openvmm` submodule.
- **Done when:**
  - `cargo build` succeeds for the host crates.
  - `cargo build -p hv --target x86_64-unknown-none` and `cargo build -p hvloader --target x86_64-unknown-uefi`
    succeed with stub entry points.
  - The initial commit exists.

#### `dev-env-setup` — Setting up the Windows dev environment
- **Depends on:** none
- **Work:**
  - Write `tools/setup-windows.ps1` (install plus a `-Check` mode), `tools/install-verus.ps1`, and
    `docs/dev-setup.md`.
  - Install QEMU for Windows (§7.4), and check the Windows Hypervisor Platform feature (the user enables it once,
    as admin).
  - Install Rust 1.100.0 and both bare-metal targets.
  - Install Verus `0.2026.11.29.f823b28` (`x86-win`) with its Z3, plus `verusfmt`.
  - Check that Docker Desktop is on the Linux engine and allows privileged containers. Pre-pull the pinned
    `azurelinux/core` and `imagecustomizer` images.
  - Set git line-ending config consistent with `.gitattributes`.
- **Done when:** `setup-windows.ps1 -Check` reports all green:
  - `qemu-system-x86_64 -accel help` lists `whpx`, and OVMF boots to the UEFI shell under WHPX;
  - `verus --version` matches the pin and verifies a hello-world proof;
  - `rustup target list --installed --toolchain 1.100.0` shows both targets;
  - a privileged container can create a loop device.

#### `verus-toolchain-spike` — Validating the Verus no_std pipeline
- **Depends on:** `repo-scaffold`, `dev-env-setup`
- **Work:**
  - Prove that `cargo verus verify` and `cargo verus build` work for a `no_std` + `alloc` crate that uses
    `vstd`, targeting `x86_64-unknown-none`, linked into both an `x86_64-unknown-none` ELF and an
    `x86_64-unknown-uefi` binary.
  - Decide the pipeline: `cargo verus build`, or plain cargo with the ghost code erased. Decide how `vstd` gets
    built for these targets.
  - Measure verification times on Windows and Linux.
- **Done when:**
  - A sample verified crate (for example, a proven bitmap allocator) passes `cargo verus verify` on Windows and
    Linux.
  - The same code links into both binaries, which run in QEMU and print a result.
  - `docs/verification.md` records the commands, the pipeline choice, and the timings.

#### `xtask-build-test` — Building xtask build and test tooling
- **Depends on:** `repo-scaffold`
- **Work:** `cargo xtask` subcommands, running natively on Windows:
  - `build` (`hvloader.efi`, `hv.elf`);
  - `verify` (`cargo verus` per crate, focus or `--verify-module`);
  - `test` (host unit tests);
  - `qemu <scenario>`, driven by `tests/scenarios/*.toml`:
    - build the FAT ESP image with `fatfs` and attach the Azure Linux root disk;
    - run `qemu-system-x86_64.exe -accel whpx` with q35, OVMF, `intel-iommu`, and `isa-debug-exit`;
    - capture serial output and map exit codes and timeouts to pass/fail;
  - `rpms`, `images`, and `openvmm`, which run the pinned Docker build container and the Image Customizer
    container (named volumes; artifacts copied to `target\images`);
  - `image` (the USB/ESP image);
  - `lint` (clippy, `verusfmt --check`, and actionlint on the workflows and actions, 2026-12-03);
  - `trust-report` (an inventory of `external_body`, `assume_specification`, `assume`, and `admit`).
- **Done when:**
  - `build`, `test`, `lint`, `verify` (on the spike crate), and `qemu boot-smoke` (with a stub EFI app that
    writes `isa-debug-exit`) work end to end on Windows, returning non-zero on failure or timeout.
  - `rpms` and `images` start the Docker image; their real content arrives with `azurelinux-images`.

#### `nested-vmx-probe` — Probing nested VMX (hard gate)
- **Depends on:** `dev-env-setup`, `xtask-build-test`
- **Work:**
  - Write a throwaway Rust UEFI probe (`tests/probes/vmx-probe`), run via `cargo xtask qemu` on Windows (Hyper-V
    L0 → QEMU/WHPX L1 → L2). It can use EFI MP Services to run VMX code on the APs before ExitBootServices.
  - Confirm WHPX nested support with the in-kernel APIC, and dump the `IA32_VMX_*` capability MSRs and CPUID.
  - Prove each of these:
    - VMXON, and a real VM entry with EPT and unrestricted guest;
    - INVEPT and INVVPID;
    - external-interrupt exits (via the LAPIC timer) and NMI exiting;
    - the VMX preemption timer;
    - the wait-for-SIPI activity state;
    - MSR and I/O bitmaps;
    - `intel-iommu` under WHPX: the DMAR table and VT-d registers are present (stretch goal: a blocked DMA
      faults);
    - guest reset;
    - an L2 payload running on at least 2 vCPUs concurrently.
  - Pin the exact QEMU build and flags.
- **Done when:** `docs/nested-probe.md` records:
  - the host build, the QEMU build and flags, and the raw MSR values;
  - pass/fail per item;
  - a go/no-go decision for M2, with the list of required fallbacks.

  If anything essential fails, a bare-metal Linux KVM runner is planned before M2. *2026-12-01:* GO, and no runner
  is needed (§7.5).

#### `design-docs` — Writing architecture and threat-model docs
- **Depends on:** `repo-scaffold`
- **Work:**
  - `docs/architecture/`, a directory of pages with Mermaid diagrams (owner request, 2026-12-01): components;
    the boot flow; the root model, including the LAPIC, NMI, and MTRR
    contracts; the world switch and run-loop protocol; the memory ownership, unmap, and deposit protocols;
    exits; interrupts, stages A and B; consoles.
  - `docs/threat-model.md`: the root is trusted; children are mutually distrusting; DMA, side channels, SMT.
  - A draft `docs/abi.md`, plus `docs/testing.md`, `docs/bare-metal.md`, and the `docs/TRUSTED.md` template.
- **Done when:**
  - The docs match §4 of this plan.
  - The user has reviewed the architecture and the threat model.
  - `docs/TRUSTED.md` defines its entry format.

#### `spec-model` — Defining hardware and abstract specs
- **Depends on:** `verus-toolchain-spike`, `design-docs`
- **Work:**
  - `crates/hv-hwspec`, the trusted models: 4- and 5-level paging and the EPT walk with memory types; VT-d root,
    context, and second-level tables; a subset of the VMX VM-entry checks; INVEPT/INVVPID/IOTLB effects on a
    ghost TLB; LAPIC and IPI delivery; a register-file model.
  - `crates/hv-spec`: abstract partitions, VPs, frame ownership, address spaces, device domains, and interrupt
    routes, plus the statements of theorems T1–T10. The ABI semantics are added later by `hv-abi-v0`.
- **Done when:**
  - Both crates verify.
  - T1–T10 are stated as Verus spec predicates over the abstract state, and the user has reviewed them against
    §6.2.
  - Every hwspec item is listed in `docs/TRUSTED.md`.

#### `ci-pipeline` — Setting up CI pipelines
- **Depends on:** `xtask-build-test`, `verus-toolchain-spike`
- **Work:**
  - ~~Create the GitHub repo.~~ Done: public `nanvix/hv`.
  - Actions on hosted Linux runners:
    - build all targets; clippy, fmt, `verusfmt`, and actionlint checks;
    - `cargo xtask verify`: one `cargo verus focus` per verified crate, under its budget, with Verus cached;
    - host tests and the trust-report diff gate;
    - RPMs and images built in the pinned Azure Linux 4 Docker image, when `docker/`, `packaging/`, or `images/`
      change, and nightly;
    - *planned (2026-12-02), owned by maint-tooling:* `linux-artifacts.yml` also runs `hv-abi`'s tests under the
      kernel's rustc 1.94.1 with edition 2021, in its build container, which already has that toolchain, and its
      path filter adds `crates/hv-abi/**`, so that an `hv-abi` change can't break `hvdrv`'s in-kernel build
      unnoticed.
  - No self-hosted runner (decision 2026-12-01): QEMU/WHPX scenarios run locally through `cargo xtask qemu`.
    Evaluate whether hosted Linux runners with KVM can run the scenarios that don't need VT-x. *Done
    2026-12-01:* KVM hangs OVMF too often, so CI runs them under TCG (§7.6).
- **Done when:**
  - The PR workflow is green.
  - The Linux-artifact job runs once `azurelinux-images` lands.
  - `boot-smoke` passes locally through `cargo xtask qemu`, and in CI if a hosted runner can run it.

#### `azurelinux-images` — Building Azure Linux root and child images
- **Depends on:** `dev-env-setup`
- **Work:**
  - **Build image:** `docker/` pins the image `FROM mcr.microsoft.com/azurelinux/core:4-2026113001`, with the
    toolchains from §7.3.
  - **Kernel packages:** `packaging/rpm` defines `kernel-hv` and `kernel-hv-devel`: the Azure Linux 4 kernel
    (6.18) spec plus a config overlay.
    - The overlay sets `CONFIG_RUST=y` and enables drivers for the QEMU devices (virtio, AHCI, NVMe, e1000e) and
      for the bare-metal test machine (for laptop-class hardware: i915/xe, iwlwifi, NVMe, USB, I2C-HID).
    - `-devel` ships the Rust artifacts that out-of-tree modules need.
    - The packages go into a local RPM repo.
  - **Images:** `images/azurelinux` holds Image Customizer configs that produce the root disk (raw, for a QEMU
    NVMe/virtio disk).
    - The 4 GiB root disk contains `kernel-hv`, the systemd units, the kernel command line (§4.9), serial
      autologin, and SSH with a key generated at build time, with no password.
    - xtask extracts `vmlinuz` and the dracut initramfs for the hv ESP.
    - The Azure Linux 4 child image is built the same way.
  - **Minimal child:** `images/minimal` holds a minimal direct-boot child kernel and initramfs for fast CI.
  - Fallback: `dnf5 --installroot` + `mkfs.ext4 -d`. Outputs are cached in CI.
- **Done when:**
  - `cargo xtask rpms` builds the kernel RPMs, and `/boot/config-*` in the image shows `CONFIG_RUST=y`.
  - The root disk boots in plain QEMU/WHPX (no hv) through its own bootloader to `multi-user.target`, with a
    serial login on ttyS1.
  - The extracted `vmlinuz` and initramfs also boot with QEMU's `-kernel`/`-initrd` and `root=PARTUUID=…`.
  - The minimal child boots to its shell marker.

#### `r4l-module-spike` — Spiking the Rust-for-Linux module
- **Depends on:** `azurelinux-images`, `repo-scaffold`
- **Work:**
  - In the Azure Linux build container, build a minimal out-of-tree Rust-for-Linux module against
    `kernel-hv-devel` (6.18, rustc 1.94.1). It provides a miscdevice, `mmap`, `pin_user_pages` via
    `kernel::bindings`, and a VMCALL stub.
  - Load it on the root disk in plain QEMU/WHPX.
  - Compile the `hv-abi` conformance tests under both the kernel's rustc and Rust 1.100.0.
- **Done when:**
  - The module loads, `/dev/hv-spike` exists, and a user-space test completes an mmap plus pin/unpin round trip.
  - `hv-abi` builds in-kernel (via `#[path]`) and with 1.100.0.
  - `docs/r4l-notes.md` lists the API gaps and records the decision: an out-of-tree module, an in-tree build
    inside `kernel-hv`, or a C shim. *Decided 2026-12-02:* an out-of-tree module with a C file inside it (§7.3).

#### `openvmm-backend-spike` — Spiking the OpenVMM virt_hv backend
- **Depends on:** `repo-scaffold`, `design-docs`
- **Work:**
  - Study OpenVMM's virt traits (`Hypervisor`, `ProtoPartition`, `Partition`, `Processor`,
    `PartitionMemoryMap`, `CpuIo`) and its `virt_kvm` and `virt_mshv` backends.
  - Fork OpenVMM as a pinned submodule, and prototype a `virt_hv` skeleton against a stub `libhv`.
  - Define these contracts:
    - run cancellation (`immediate_exit` plus a signal kick);
    - cross-thread interrupt assertion;
    - HLT wakeup;
    - APIC state transfer;
    - guest-memory and GVA-translation callbacks;
    - integration with the `hv1` emulator.
- **Done when:**
  - The skeleton compiles for `x86_64-unknown-linux-gnu` in an Azure Linux 4 container.
  - `docs/openvmm-integration.md` lists the required hypercalls, run-page fields, exit messages, and threading
    and kick contracts. These are the inputs to `hv-abi-v0`.

#### M1 — Bare-metal bring-up

#### `uefi-loader` — Building the hvloader UEFI app
- **Depends on:** `xtask-build-test`
- **Work:** `hvloader` (`x86_64-unknown-uefi`, the `uefi` crate; trusted code):
  - Read `\EFI\hv\hv.toml` (§4.2), then load `hv.elf`, the root `vmlinuz` (bzImage), the initramfs, and the
    cmdline.
  - Allocate hv-reserved memory, including a page below 1 MiB for the AP trampoline.
  - Collect the UEFI memory map, ACPI RSDP, SMBIOS, and GOP mode.
  - Build the initial page tables for hv's entry.
  - Call ExitBootServices and jump to hv with `BootInfo` (`hv-abi::boot`).
- **Done when:**
  - In QEMU/OVMF, hvloader loads everything listed in `hv.toml`, exits boot services, and jumps to hv.
  - The hv stub prints a BootInfo summary on COM1: memory-map size, RSDP, GOP mode, payload addresses.
  - `boot-smoke` passes.

#### `hv-early` — Bringing up hv entry and consoles
- **Depends on:** `uefi-loader`, `spec-model`
- **Work:** the hv ELF (`x86_64-unknown-none`, higher half):
  - entry assembly;
  - verified BootInfo validation;
  - consoles (optional 16550 serial, a GOP framebuffer text console, the memory log ring) and a panic handler;
  - GDT, TSS, and IST stacks; the IDT and exception stubs;
  - a verified hv page-table builder (W^X, NX, SMEP/SMAP);
  - a per-CPU area via the GS base.
- **Done when:**
  - hv runs on its own verified page tables with all the protections above enabled.
  - Exceptions print a diagnostic and halt; test hooks trigger #UD and #PF.
  - Serial, GOP, and the log ring all work.
  - BootInfo validation and page-table construction verify.

#### `frame-ownership` — Verifying frame ownership and allocators
- **Depends on:** `spec-model`
- **Work:**
  - A verified frame ownership table over all RAM (`Hv`, `Root`, `Shared(Root,P)`, `HvPool`, `Reserved`/MMIO),
    built from the validated memory map. RMRR and ACPI regions are marked `Reserved` before any allocation.
  - The hv pool allocator.
  - Disjointness and conservation proofs, plus host unit tests.
- **Done when:**
  - The table and allocator verify: disjointness, conservation, and no allocation from `Reserved`.
  - Host tests pass over memory-map fixtures from QEMU (§8.1). Fixtures from real hardware follow on the bare-metal
    test machine (`baremetal-laptop`), with no stand-in from the development laptop (2026-12-02).

#### `acpi-parse` — Verifying ACPI parsing
- **Depends on:** `verus-toolchain-spike`
- **Work:**
  - Verified, bounds-checked parsers for RSDP, RSDT/XSDT, MADT, FADT, MCFG, DMAR (DRHD, RMRR, ATSR), HPET, and
    SRAT. DMAR is parsed first.
  - A `cargo-fuzz` harness, and fixtures from QEMU q35 and from real hardware (§8.1).
- **Done when:**
  - The parsers verify: bounds and checksums are checked, and they are panic-free.
  - All fixtures parse correctly.
  - The fuzz harness runs for at least 1 hour with no findings.

#### `smp-bringup` — Bringing up SMP, timers and locks
- **Depends on:** `hv-early`, `acpi-parse`, `frame-ownership`
- **Work:**
  - An x2APIC/xAPIC driver.
  - TSC calibration from CPUID 0x15, else against the PM timer or the HPET, with CPUID 0x16's base frequency as the
    last resort.
  - AP startup via INIT-SIPI-SIPI with a real-mode trampoline, and per-CPU initialization with machine checks
    enabled; SMT siblings then park in hv for good (§4.2). The SMT opt-in comes with `perf-hardening` (§4.4).
  - A verified ticket spinlock and generation-numbered per-CPU mailboxes with acks and retries (VerusSync).
  - The NMI kick mechanism.
- **Done when:**
  - `boot-smoke` and `smp-smoke` pass with `-smp 8` (every core of the bare-metal test machine later).
  - The TSC is calibrated.
  - The lock and mailbox protocols verify.
  - The NMI kick round trip works on every CPU.

#### M2 — VMX core and root context

#### `virt-arch-abstraction` — Defining the virtualization arch abstraction
- **Depends on:** `spec-model`, `nested-vmx-probe`
- **Work:** an arch-neutral virtualization interface (control-block operations, normalized exit reasons, a
  nested-paging format trait, event injection, invalidation), so the SVM backend slots in later. It hooks into
  `hv-spec`.
- **Done when:**
  - VMX code is written against the interface only.
  - A mock backend passes unit tests.
  - The interface's spec hooks verify.

#### `vmx-enable` — Enabling VMX on all CPUs
- **Depends on:** `smp-bringup`, `virt-arch-abstraction`
- **Work:**
  - VMX capability discovery and required-feature checks, virtual NMIs included (§4.3), with the fallbacks found by
    `nested-vmx-probe`. The HLT activity state is offered only when no hypervisor runs below hv (§4.3).
  - `PSCHANGE_MC_NO` for `ept-manager`: `IA32_ARCH_CAPABILITIES` bit 6, read only if CPUID.(7,0):EDX[29] is set; a
    CPU without the MSR counts as affected by iTLB multihit. Children get 2 MiB EPT leaves only when every CPU has it
    and supports 2-MByte EPT pages (`IA32_VMX_EPT_VPID_CAP` bit 16, #781).
  - `IA32_FEATURE_CONTROL` handling, including the lock bit and the SMX/TXT cases (§3.3), and the CR0/CR4 fixed
    bits.
  - VMXON on every CPU; VMCS allocation, VMCLEAR, and VMPTRLD.
  - A typed VMCS shadow with verified VM-entry validity (T8), and launch-state tracking.
  - Tracked for after v0: lift the PAE refusal. In v0, DispatchVp refuses a VP in 32-bit PAE paging mode (CR0.PG and
    CR4.PAE set, EFER.LMA clear) with INVALID_REGISTER_VALUE: hv-vmx doesn't reload the PDPTEs after a VMM's paging
    write, and acceptance, a function of the registers, can't tell those states from the guest's own (hv-spec's
    `state_valid`; orchestrator, 2026-12-03). Reload the PDPTEs from guest memory through the verified walker
    (`guest-pt-walker`), as MOV to CR3 does, then accept PAE mode. v0's children are 64-bit and never stop in it.
- **Done when:**
  - VMXON succeeds on all CPUs in QEMU/WHPX.
  - A trivial guest runs and exits on each CPU.
  - T8 verifies for the VMCS shadow.

#### `ept-manager` — Verifying the EPT manager
- **Depends on:** `frame-ownership`, `spec-model`
- **Work:**
  - Verified EPT map, unmap, protect, and split with 4K, 2M, and 1G pages. Memory types come from the normalized
    host physical-type map (fixed, variable, and default MTRRs plus firmware resources).
  - A child large mapping as a 2 MiB leaf, or, unless every CPU has `PSCHANGE_MC_NO` and 2-MByte EPT pages, as one
    table of 512 4 KiB entries, each with the mapping's rights. Unmap and protect rewrite the 512 entries one at a
    time, since an atomic swap of the table would need a pool frame and protect can't fail; unmap then frees the
    table. Both backings give the same view (§2.2, §4.5).
  - Refinement to the abstract maps.
  - Verified invalidation: per-partition EPT generations, a lazy per-CPU flush at dispatch, and acked NMI kicks
    (ghost TLB, T4).
- **Done when:**
  - All operations and the invalidation protocol verify.
  - Host tests cover large-page splits and memory types.

#### `root-vmx` — Virtualizing the root context
- **Depends on:** `vmx-enable`, `ept-manager`
- **Work:** one root VMCS per physical CPU that runs the root (§4.3), with:
  - an identity EPT: RAM minus hv frames; MMIO UC unless the MTRRs say otherwise; IOMMU MMIO hidden; IPAT=0; large
    pages even on CPUs affected by iTLB multihit, an accepted risk because the root is trusted for availability;
  - the LAPIC contract;
  - the NMI policy, with NMI exiting and virtual NMIs, and the restartable VM entry (§4.3);
  - virtualized MTRR reads and writes, in one shadow for the whole root, each write taking effect through two
    acknowledged invalidations of the root (§4.3);
  - the CPUID policy: VMX and the hypervisor bit hidden (MONITOR/MWAIT too under nested VMX); the discovery leaves
    present; the XSAVE allowlist;
  - the MSR policy, default-deny, with `IA32_MISC_ENABLE`'s pinned bits and microcode loads blocked; the I/O
    bitmap: sleep requests other than S5 refused, COM1 hidden (§4.3, §4.7);
  - the x2APIC switch, its lock, and the ICR intercept, and the verified INIT/SIPI state machine with parked APs
    on every platform, re-INIT included (§4.2);
  - hv's ownership of CR0.PE and CR0.PG, with the writes that toggle them, and LMSW, applied as the processor
    would (§4.3);
  - exit handlers for CPUID, MSR, CR, XSETBV, INVD (run as WBINVD), GETSEC, VMX instructions (#UD), VMCALL from
    root user mode (#UD), HLT under nested VMX (§4.3), and triple faults and EPT violations (an explicit platform
    reset).
- **Done when:**
  - All CPUs run a root context in VMX non-root mode with these policies in place.
  - The INIT/SIPI state machine and the exit handlers verify.
  - A simple root payload runs on all CPUs.

#### `root-test-payloads` — Testing the root context with payloads
- **Depends on:** `root-vmx`
- **Work:** bare-metal test payloads booted as the root instead of Linux, in the style of kvm-unit-tests. They
  cover CPUID, MSRs, port I/O, exceptions, NMIs, MTRR writes, and SMP INIT-SIPI, including re-INIT.
- **Done when:** `vmx-root-payloads` passes on every CPU.

#### M3 — Azure Linux root

#### `linux-direct-boot` — Booting root Linux directly
- **Depends on:** `root-vmx`, `azurelinux-images`
- **Work:** an hv Linux boot-protocol loader, with a checklist tied to `kernel-hv`:
  - verified setup-header parsing;
  - relocatable placement and alignment, and `init_size`;
  - cmdline and initrd address limits, and `xloadflags`;
  - `boot_params`: e820 built from the ownership table with RMRR/ACPI ranges reserved, `setup_data` for large
    e820 maps, `acpi_rsdp_addr`, `screen_info` for GOP/efifb, and an SMBIOS strategy;
  - the 64-bit entry state: GDT, identity paging, CR0/CR4/EFER, IF=0, and RSI pointing at `boot_params`;
  - `kernel-hv`'s one upstream-bound patch, in `git format-patch` form under `packaging/rpm/kernel-hv/`: a locked
    x2APIC without interrupt remapping falls back to physical mode with APIC IDs ≤ 255 (§4.3; owner, 2026-12-02).
    It ships from the `.hv1` release on (#695, #697), and the root boots without `noapic`; the owner submits it
    upstream.
- **Done when:**
  - hv boots the Azure Linux `vmlinuz` plus dracut initramfs as the root. Linux brings up all CPUs and mounts
    the root filesystem via `root=PARTUUID`.
  - The boot-protocol setup verifies.
  - Tests pass for non-default load addresses, a large initrd, a fragmented e820 map, and SMP.

#### `acpi-root-view` — Building the root ACPI view
- **Depends on:** `acpi-parse`, `frame-ownership`
- **Work:**
  - Verified construction of root-owned RSDP, RSDT, and XSDT copies without the DMAR and the IVRS, with
    correct checksums, placed in root-reserved memory.
  - Validation of every referenced physical pointer. An invalid firmware table, DSDT, or FACS stops the boot in v0
    (owner, 2026-12-02; §4.2).
  - Every RMRR, IVMD range, and copied ACPI region is reserved in the e820 map.
- **Done when:**
  - The construction verifies.
  - In the root, `/sys/firmware/acpi/tables` has no DMAR and `dmesg` shows no ACPI checksum errors.
  - `/proc/iomem` shows the RMRR and ACPI ranges as reserved.

#### `vtd-iommu` — Verifying the VT-d IOMMU driver
- **Depends on:** `acpi-parse`, `ept-manager`
- **Work:**
  - DRHD discovery, and takeover of firmware-enabled VT-d if present. On bare metal, a catch-all unit
    (`INCLUDE_PCI_ALL`) is required, with a development-only `hv.toml` override for QEMU (§4.2). If firmware's
    invalidation queue won't stop, the takeover times out and hv refuses to start, with a clear log line
    (2026-12-03, confirmed by the owner): in QEMU, a unit turns its queue off only if the last descriptor that it
    fetched was a wait. The bare-metal bring-up steps revisit it.
  - Root and context tables, and second-level tables that share the verified paging code with EPT where the
    formats match.
  - A root identity domain that excludes hv frames, with RMRRs identity-mapped. Its cache proof holds after every
    individual table write, not only after each whole hide or reveal: in every intermediate state, whatever a unit
    may walk or cache maps only frames that the root's devices may reach at that point (owner, 2026-12-02).
  - ATS, PRI, and PASID stay disabled.
  - Queued invalidation with wait descriptors and read/write drain; fault reporting, at boot and, once the root
    runs, whenever the root asks for stats or reads the log (owner, 2026-12-02).
  - The hardware models in `hv-iommu` (`caps::spec`, `regs::spec`, and `descriptor::spec`), approved by the
    owner on 2026-12-02.
  - It hooks into early boot right after DMAR parsing (§4.2). Interrupt remapping is deferred.
- **Done when:**
  - The driver verifies.
  - VT-d runs with the root identity domain under QEMU's `intel-iommu`.
  - A DMA aimed at an hv frame faults and is logged.
  - The firmware-takeover path is exercised, on the bare-metal test machine if QEMU can't.

#### `root-linux-boot` — Validating Azure Linux root boot
- **Depends on:** `linux-direct-boot`, `acpi-root-view`, `vtd-iommu`, `root-test-payloads`
- **Work:**
  - QEMU/WHPX scenarios on q35 with `intel-iommu`, NVMe, virtio, and e1000e devices. `root-azurelinux` boots
    Azure Linux 4 from the NVMe root disk to `multi-user.target` with all CPUs online, devices working, DMAR
    hidden, and hv memory reserved.
  - The `root-dma-isolation` negative test.
  - CPU offline/online, plus the reboot and poweroff paths.
- **Done when:**
  - `root-azurelinux` and `root-dma-isolation` pass locally through `cargo xtask qemu`.
  - CPU hotplug, reboot, and poweroff work.

#### M4 — Root interface

#### `hv-abi-v0` — Defining hypercall ABI v0
- **Depends on:** `design-docs`, `spec-model`, `openvmm-backend-spike`
- **Work:**
  - `crates/hv-abi`: zero dependencies, `no_std`, plain Rust with an MSRV at or below 1.94.1. It defines:
    - the root-only CPUID discovery leaves and the TLFS-style VMCALL calling convention (§4.8);
    - the call codes, input/output structs, and status codes;
    - the run-page layout, including `immediate_exit` and the exit messages in the TLFS layouts;
    - the boot protocol.
  - The ABI semantics, written as Verus specs in `hv-spec::abi`.
  - `docs/abi.md`, which incorporates the requirements from `openvmm-backend-spike`.
- **Done when:**
  - `hv-abi` compiles under rustc 1.94.1 (the in-kernel `#[path]` build) and under 1.100.0.
  - The spec verifies.
  - The user has reviewed `docs/abi.md`, and the ABI is tagged v0. *Met on 2026-12-02: the tag `abi-v0`.*

#### `guest-pt-walker` — Verifying the guest page-table walker
- **Depends on:** `spec-model`, `ept-manager`
- **Work:**
  - A verified GVA→GPA walker for real mode, protected mode, PAE, and 4- and 5-level long mode, with permission
    checks, plus guest-memory accessors.
  - It's used to fetch up to 15 instruction bytes for MMIO intercepts, and by `TranslateGva`.
- **Done when:**
  - The walker verifies against the hwspec paging model for every mode.
  - Differential tests against a reference model, and fuzzing, pass.

#### `hypercall-core` — Implementing the verified hypercall core
- **Depends on:** `hv-abi-v0`, `root-linux-boot`, `ept-manager`, `guest-pt-walker`
- **Work:**
  - **Dispatcher:** root-only privilege checks, TOCTOU-safe copies of the input and output pages, and rep calls
    with continuation.
  - **Partition manager:** create, delete, properties, finalize; create fails with `NO_RESOURCES` when the table is
    full (§4.5).
  - **Deposit and withdraw:** only pages from the dedicated `hvdrv` allocator are accepted. They're removed from
    the root's EPT and IOMMU domain, with invalidation on all CPUs and an IOTLB drain. Every frame that returns to
    the pool is zeroed before hv reuses it or the root withdraws it (§4.5).
  - **GPA map, unmap, and protect,** under the v0 lock that serializes the partition and memory calls, with the
    acked unmap protocol (§4.5).
  - **VPs and policy:** VP create and delete; get/set registers and state; `TranslateGva`; assert interrupt /
    inject event; the CPUID/MSR policy.
  - **Diagnostics:** `LogRead` and `Stats`.
  - Proofs that every call preserves the global invariant (T1–T5, T7, T10).
- **Done when:**
  - Every v0 root hypercall except `DispatchVp`, which belongs to `world-switch`, is implemented and verified.
  - Negative tests pass: malformed inputs, overlapping or non-root frames, a full partition table, and rep
    continuation.
  - The calls are exercised from a root-side test tool.

#### `world-switch` — Implementing the root-dispatched world switch
- **Depends on:** `hypercall-core`
- **Work:**
  - `DispatchVp`, implementing §4.4: save the root, load the child VMCS, run, and return on VMM-bound exits or on
    any physical interrupt.
  - The verified atomic VP run-owner state machine.
  - VMCLEAR on return, with acked release by the old CPU and launch-state tracking; the shared child VPID and its
    per-CPU flush rule (owner, 2026-12-02; §4.4).
  - State-switch obligations generated from the CPUID/MSR allowlist. The v0 hidden set stays masked (AMX/XFD,
    PKS, CET, WAITPKG, Intel PT, LBR, and the PMU), and hv owns CR0.CD/NW and the CR4 enables of KL, CET, PKS,
    UINTR, and FRED (#646; owner, 2026-12-02). A child's CR0 write that also changes PG is emulated in hv, as
    the root's is (2026-12-03).
  - Event injection and interrupt/NMI windows, with NMI exiting on every child (§4.3).
  - Bounded time in hv (owner, 2026-12-02; §4.4): return to the root after reflecting an exception whose exit
    interrupted another event delivery (IDT-vectoring information valid), and after 64 consecutive exits that hv
    handled itself.
  - Resuming the VP after a spurious EPT violation, one that the current EPT allows, as a protect of a
    table-backed large mapping can cause (§4.5).
  - Speculation mitigations: IBPB on both directions of every dispatch (owner, 2026-12-02), VERW, RSB fill, BHI.
  - Verified state isolation (T6).
- **Done when:**
  - `DispatchVp` runs a child test payload from the root.
  - Physical interrupts that arrive while the child runs reach the root.
  - A child test payload in an exception-delivery loop (#AC or #DB) doesn't keep its CPU from the root.
  - A VP migrates correctly between CPUs.
  - T6 verifies, and the mitigations are applied on every partition change.

#### `hvdrv-module` — Writing the hvdrv Rust-for-Linux module
- **Depends on:** `hypercall-core`, `world-switch`, `r4l-module-spike`
- **Work:** `root/hvdrv` ("Dual MIT/GPL"), packaged as the `hvdrv-kmod` RPM for `kernel-hv`, unsigned for now (§7.3):
  - a start from `root/hvdrv-spike`: its layout, the `#[path]` include of `hv-abi`, the C file, and the build;
  - discovery via CPUID, and VMCALL wrappers;
  - `/dev/hv` as decided (§4.9, `docs/hvdrv.md`): the typed ioctls and the allowlisted `HVCALL` pass-through,
    defined in plain Rust by the `hvdrv-uapi` crate (`root/hvdrv/uapi`), which `hvdrv` includes through `#[path]`
    and `libhv` depends on. It's root-only and scoped to each open file's partitions, with a udev rule and an
    SELinux policy module if SELinux is enforcing;
  - `pin_user_pages` with `FOLL_LONGTERM`, plus batched map hypercalls. A 2 MiB chunk gets a large-page entry when
    it lies whole inside one map call's range at an aligned GPA and its pinned frames are contiguous and aligned,
    checked on the frames rather than on folio orders; everything else gets 4 KiB entries. A range that the child
    gets without write rights is pinned for reading alone where the VMM could make it writable itself, and refused
    otherwise, with the check and the pin under one hold of the mmap lock (§4.9; owner, 2026-12-03, #934);
  - the deposit allocator;
  - the run-loop protocol from §4.4, guarded by disabling interrupts;
  - autoload via `modules-load.d`.
- **Done when:**
  - `hvdrv-kmod` installs into the root image and autoloads.
  - All ioctls work.
  - The run-loop stress tests pass: interrupt storms, reschedule IPIs, signals, and CPU hotplug.

#### `libhv-hvctl` — Building libhv, hvctl and the test VMM
- **Depends on:** `hvdrv-module`, `hv-abi-v0`
- **Work:**
  - `root/libhv`: a safe `std` Rust API over `/dev/hv`, on `hvdrv-uapi`'s types (`docs/hvdrv.md`): one open file
    per VMM, shared by its VP threads; the typed ioctls; `HVCALL` with `hv-abi`'s encodings; and each VP's
    `mmap`ed run page.
  - `root/hvctl`: list, create, start, stop, pause, resume, destroy, console, log, and stats. It reads TOML
    manifests from `/etc/hv/partitions` (§4.9), and `hv-partition@.service` units supervise the OpenVMM
    processes. It opens its own `/dev/hv` file to read hv's log and counters; in v0, `stats` is hv-wide only.
  - `root/hv-testvmm`.
  - Everything ships as the `hv-tools` RPM in the root image.
- **Done when:**
  - `hvctl` manages an `hv-testvmm` child through its whole lifecycle.
  - `child-payload` passes.

#### M5 — Linux children

#### `openvmm-virt-hv` — Adding the OpenVMM virt_hv backend
- **Depends on:** `libhv-hvctl`, `openvmm-backend-spike`
- **Work:** a `virt_hv` crate in the OpenVMM fork that implements the virt traits over `libhv`, modeled on
  `virt_kvm` and `virt_mshv`:
  - `PartitionMemoryMap` via `hvdrv` pinning (`docs/r4l-notes.md`):
    - Guest RAM is anonymous, memfd, or hugetlbfs memory, because a shared mapping of a regular file can't be
      pinned long-term for writing.
    - It's 2 MiB-aligned in both the VMM's and the guest's address spaces, so that `hvdrv` can map it with large
      pages.
    - THP through `madvise`, and hugetlb pages reserved through `vm.nr_hugepages`, give 2 MiB-contiguous frames.
      A memfd gets THP only when the root's `transparent_hugepage/shmem_enabled` is `advise` or higher, unless
      it's a hugetlb memfd (`MFD_HUGETLB`).
    - In v0, `virt_hv` refuses device memory regions (`supports_device_memory` is false), and every VA
      invalidation or remap of a mapped range comes after `UNMAP_GPA`, since `hvdrv` pins a snapshot of the pages
      (2026-12-03).
    - Until `hvdrv` pins read-only ranges (#934's option (c), owner, 2026-12-03; §4.9), a read-only guest range is
      served from a copy, writable anonymous memory that the child maps read-only. The source stays immutable
      while it's mapped, and each copied range is logged.
  - the run loop and exit translation;
  - port I/O and MMIO via `x86emu`, with register and GVA support;
  - pushing the CPUID/MSR policy;
  - forwarding Hyper-V MSRs and hypercalls to the `hv1` emulator;
  - the user-mode APIC (`virt_support_apic`) with event injection;
  - run cancellation and kicks;
  - VP state get/set.

  It's built in the Azure Linux 4 container and packaged as the `openvmm-hv` RPM. Its PRs go to nanvix/openvmm's
  `hv/main`, its CI runs from nanvix/hv's `virt-hv.yml` on a fork ref, and it takes `libhv` as a Cargo git
  dependency pinned by `rev` (2026-12-03).
- **Notes** (`libhv-hvctl`'s findings, 2026-12-02):
  - OpenVMM has no default firmware, so its command line names the UEFI firmware, and a direct boot needs `--hv`
    for VMBus devices.
  - OpenVMM's disk and firmware options can't hold `,`, `;`, `[`, or `]` in paths.
  - `hvctl console` follows the console output of a partition's latest run with `journalctl --invocation=0`,
    which needs systemd 257 or later; Azure Linux 4 ships 258.
  - The `toml` crate writes a string that holds both quote types as a multi-line string, which hvloader rejects,
    so xtask writes `hv.toml` by hand.
- **Done when:**
  - OpenVMM with `virt_hv` boots a minimal Linux child to its shell marker.
  - `openvmm-hv` is in the root image.

#### `linux-child` — Booting Linux child partitions
- **Depends on:** `openvmm-virt-hv`
- **Work:**
  - Minimal direct-boot children (serial console, for fast CI).
  - Azure Linux 4 guest images via UEFI (`mu_msvm`) and VMBus (storvsc, netvsc).
  - SMP children, whose APs start through the user-mode APIC's INIT/SIPI.
  - Several concurrent children, with `hvctl` manifests and console routing.
- **Done when:** `child-linux`, `child-linux-smp`, and `child-azurelinux` pass.

#### `child-tests` — Testing Linux children and isolation
- **Depends on:** `linux-child`
- **Work:** QEMU scenarios:
  - `children-4x`;
  - `lifecycle-churn`, with ownership accounting;
  - map/unmap stress while VP threads migrate between CPUs;
  - `isolation-negative`: cross-partition GPA probes, malicious hypercall inputs, invalid VP state;
  - a child triple fault that stays isolated to that child;
  - a root reboot with children running.
- **Done when:** all of them pass, and `lifecycle-churn` leaks zero frames.

#### M6 — Performance, hv-resident interrupts, bare metal

#### `vlapic-hv` — Verifying the hv-resident vLAPIC
- **Depends on:** `child-tests`
- **Work:** a verified vLAPIC inside hv:
  - x2APIC mode through MSR exits first, then xAPIC mode, whose APIC page hv emulates with a verified MOV decoder;
    the APIC-access page and APIC-write exits come with APICv (2026-12-06);
  - the APIC timer's three modes on `hvdrv`'s hrtimer at the deadline that hv reports, with hv returning to the root
    when a running VP moves its deadline earlier; the VMX preemption timer comes later, an optimization whose hardware
    model needs the owner, and hv doesn't share the root's LAPIC timer (2026-12-06);
  - IPIs, including INIT/SIPI;
  - priorities, TPR, and EOI;
  - APICv and posted interrupts when available;
  - halt handling in `hvdrv` (an hrtimer plus a wake): at first, a halted VP that another VP's IPI wakes is woken
    through the sender's DispatchVp, which returns the VPs to wake, until hv-ctl's notifications spare the sender
    that return (2026-12-06);
  - hv → root notifications through a virtual hv-ctl PCI device with MSI-X, on a PCI segment of its own that the
    root's ACPI view describes, whose ECAM range and register window hv emulates (provisional, 2026-12-06;
    `docs/architecture/hv-ctl.md`);
  - `virt_hv`'s stage B, in which hv keeps the whole APIC, as the Microsoft hypervisor does for OpenVMM's MSHV
    backend, rather than OpenVMM's user-mode APIC with offloaded vectors (2026-12-06).
- **Done when:**
  - Children run with the hv vLAPIC, using APICv when it's available and the verified fallback otherwise.
  - The vLAPIC verifies.
  - The child scenarios pass in both modes.
  - IPI round-trip latency improves over stage A.

#### `perf-hardening` — Optimizing performance and hardening
- **Depends on:** `child-tests`
- **Work:**
  - A VPID per VP, which T4's reuse rule then covers: done under VMX (#2398, §4.4). v0 gave all children one VPID,
    and the owner rejected per-VP VPIDs for v0 only.
  - Lazy cross-CPU VMCLEAR instead of a VMCLEAR on every dispatch.
  - Fewer MSR switches.
  - Exit-latency microbenchmarks (CPUID, port I/O, MMIO, IPI round trips), and Linux-child benchmarks against
    KVM.
  - The SMT opt-in (`[hv] smt` in `hv.toml`), together with Linux core scheduling of the VP threads, which isolates
    siblings when SMT is on (§4.4, #2399). Its isolation on real siblings is a physical check, deferred to v2 (#2111).
  - Fuzzing of hypercall inputs and of the guest-visible surfaces.
  - ENCLS exiting for the root, answered with #UD wherever the processor allows it (#2400; the hardware model
    already had it): in v0, ENCLS ran untrapped, with SGX hidden from the root (owner, 2026-12-02; §4.3). Its check
    on a processor that offers the control is physical, deferred to v2 (#2111).
- **Done when:**
  - The results are recorded in `docs/perf.md`, each set labeled with its nesting. A set on bare metal, and the
    benchmarks against KVM, are deferred to v2, and unmeasured until then (#2053, #2401).
  - Lazy VMCLEAR lands with its proofs. Its physical timings are deferred to v2 (#2397).
  - The fuzzing campaigns run in CI.

#### `crash-diagnostics` — Adding crash diagnostics
- **Depends on:** `root-linux-boot`
- **Work:**
  - A persistent log region that survives warm reboot, and a GOP panic screen, shown for a configurable delay
    before the reset: 30 s by default on bare metal, and none in tests (2026-12-03).
  - `hvctl log`, and a software hv watchdog, since nested WHPX offers no PMU (2026-12-03). A CPU that has been in
    hv for more than 2 s gets an NMI kick that makes it report where it is; if hv isn't stopping 100 ms later, the
    CPU that noticed stops hv itself. Under a hypervisor, both limits are five times longer (10 s and 500 ms),
    because the host may deschedule a vCPU while it's in hv.
  - The MCE policy, option A (2026-12-03, confirmed by the owner; implemented last): the
    root keeps handling its own machine checks; a child's machine check exits to hv, whose child exception bitmap
    includes #MC; and a machine check in hv or in a child makes hv log the MCA registers, save the persistent log,
    show the panic screen, and reset. Option C, classifying machine checks and forwarding them, is revisited on the
    bare-metal machine.
  - Structured exit and stats counters, as additive `Stats` fields. v0's `Stats` has no DMA-fault counter: a DMA
    fault is logged, and a counter may join these fields later (2026-12-03).
- **Done when:**
  - After an induced hv panic and a warm reboot, the persistent log is readable and the panic screen was shown.
  - `hvctl log` streams the log ring.
  - The watchdog catches an induced hang.

#### `baremetal-laptop` — Running hv on bare metal
- **Target:** a dedicated Intel test machine, not the development laptop (owner decision 2026-12-01). The ID
  stays as it is for continuity. The laptop-specific items below apply only when the test machine has
  matching hardware.
- **Depends on:** `child-tests`, `crash-diagnostics`
- **Work:**
  - **USB image:** built by the Image Customizer and `xtask image`, holding an ESP (hvloader, `hv.elf`,
    `hv.toml`, the `kernel-hv` `vmlinuz` and initramfs) plus the Azure Linux root partition.
  - **Docs:** firmware with VT-x and VT-d on; Secure Boot off; the disk-encryption recovery key and the
    device-policy check as prerequisites (§3.3).
  - **`kernel-hv` overlay for laptop hardware:** i915/xe, iwlwifi plus `linux-firmware`, NVMe, USB, I2C-HID.
    Fallbacks: efifb/simpledrm and USB Ethernet.
  - **CPU and platform details:** normalized child CPUID for the hybrid P/E cores; RMRRs and the iGPU;
    MWAIT/HWP passed through to the root; TXT/`IA32_FEATURE_CONTROL` checks.
  - Scrubbed memory-map fixtures from the test machine, for `frame-ownership`'s host tests (§8.1).
  - The internal NVMe is never mounted read-write.
  - A bring-up checklist.
  - **A self-running stick** (owner, 2026-12-04; §2.2's bare-metal row). Its first cut, built before the test machine
    is named: the stick's partitions and mounts, with Linux's internal-storage drivers kept from loading; hvloader's
    native mode, a one-shot boot, and its record of each boot; a minimal controller that runs a plan of boots, keeps
    its state across resets, and packs the results and powers off; and a probe that collects the machine's facts.
    The probe's predictions, the report tool, and a host replay of the boot record follow.
- **Done when** (deferred to v2 by the owner, 2026-12-18: no iteration is authorized before then, and each item that
  needs the test machine stays unverified until it runs; #2053, with #2071, #2072 and #2111):
  - With the user's approval, the test machine boots hv from USB.
  - The Azure Linux root reaches `multi-user.target` with display, USB, and network working (or with documented
    fallbacks).
  - At least one Linux child runs.
  - `docs/bare-metal.md` records the checklist and the findings.

#### M7 — Windows Server 2025

#### `hyperv-enlightenments` — Supporting Hyper-V enlightenments
- **Depends on:** `linux-child`, `vlapic-hv`
- **Work:**
  - Correctness first (step 1): forward the Hyper-V synthetic MSRs and hypercalls to OpenVMM's `hv1` emulator. A
    child's VMCALL exits with `HYPERCALL_INTERCEPT` and completes through the register page, the overlay pages are
    written in place in the child's RAM, and hv tells its own calls from TLFS hypercalls by their caller. Step 1
    doesn't advertise the paravirtual remote TLB flush and IPI hypercalls, so guests flush their TLBs and send IPIs
    as on hardware (owner, 2026-12-03).
  - Then (step 2) add verified fast paths in hv: the reference TSC page, VP index, the APIC EOI/ICR/TPR MSRs,
    synthetic timers, SynIC, the VP assist page, and the flush and IPI hypercalls. Each is opted into per
    partition, at setup, and a new child's default MSR policy keeps holding only the architectural MSRs, so hv
    handles a synthetic MSR only for a VMM that opted in (owner, 2026-12-03).
  - Step 2's ABI, additive to v0 and designed before it's built (#1117; orchestrator, 2026-12-03, as hv-abi-v0
    recommended; confirmed by the owner, 2026-12-04): a root-only discovery leaf `4000_0006h`, one bit per fast
    path; `SetHypercallPolicy`, a list of the TLFS call codes that hv handles for a child, empty by default; fast
    paths that are all-or-none units, with their dependencies checked; the hypercall page as fast path 0, which
    every hypercall policy needs, with hv keeping the guest OS ID and hypercall MSRs and raising the TLFS's #UD
    itself; both TLFS calling forms, with hv returning every error status itself; moved state through TLFS register
    names and new `GetVpState` types; and processor sets that name VPs by hv's VP index (`docs/abi.md`,
    `docs/architecture/enlightenments.md`).
- **Done when:**
  - Linux children detect and use the enlightenments (Hyper-V clocksource, SynIC, stimer, paravirtual TLB flush
    and IPI).
  - The fast paths verify and match the forwarded path's behavior in tests.

#### `windows-child` — Booting Windows Server 2025 children
- **Depends on:** `hyperv-enlightenments`, `child-tests`
- **Work:**
  - OpenVMM devices: UEFI (`mu_msvm`), VMBus storvsp (disk and DVD), netvsp (consomme or TAP), synthetic video
    with VNC, and input.
  - Image-prep docs (§8.3).
  - Install and boot under hv; run mixed Linux and Windows children. The install and the boot are deferred to v2
    (owner, 2026-12-18; #2069).
  - A `windows-server` scenario, run locally (manually or on a schedule).
- **Done when** (deferred to v2 with the install, and unverified until then; #2069):
  - A Windows Server 2025 child boots to login with disk and network under hv.
  - Mixed children run together.
  - `windows-server` runs nightly.

#### M8 — AMD

#### `svm-backend` — Adding the AMD-V/SVM backend
- **Depends on:** `virt-arch-abstraction`. It ran in parallel with the DispatchVp chain, which is on `main`, on the AMD
  development host, whose WHPX gives QEMU guests nested SVM (owner, 2026-12-04).
- **Work** (designed in `docs/architecture/svm-backend.md`, #1329):
  - `hv-svm`, which implements the virtualization interface's traits as they stand, so the run loop, exit routing,
    event planning, INIT/SIPI, and their proofs serve SVM unchanged. It proves the interface's contracts against new
    SVM hardware models in `hv-hwspec`, so only SVM's instruction wrappers and entry trampoline join the trusted base.
    Each model goes to the owner; while the owner is away, they merge in stack order under the orchestrator's
    provisional approval, once two other lines have checked each against AMD's manuals (2026-12-05; §2).
  - The VMCB; NPT, reusing the verified paging code through the nested-format trait and `hv-ept`'s generic
    managers, with WC and WP in hv's PAT; ASIDs, one nested root each, with fresh ASIDs instead of flushes by ASID.
  - The AMD-Vi IOMMU, once the root runs under SVM, and an SVM entry-check spec.
  - The backend does without next-RIP saving, decode assists, flush-by-ASID, and virtual NMIs, which QEMU's TCG
    lacks, so CI runs the SVM scenarios under TCG (owner, 2026-12-03). The probe showed that TCG runs nested SVM
    with NPT (#1059, #1060, part 0; §7.6). The scenarios come in stages: `svm-probe`, `svm-smoke`, `svm-guest`, and
    `svm-root-smoke`, then the child scenarios. TCG also lacks XSAVEC and XSAVES, without which hv runs no child
    through DispatchVp, so the child scenarios that do run under nested SVM on the AMD development host, and CI runs
    `svm-child-smoke` (orchestrator, 2026-12-05, provisionally; §7.6).
  - **The order** (orchestrator, 2026-12-05: with no Intel host, SVM is how hv runs children, so M8 is the critical
    path): `svm-smoke`'s stage 1 and `svm-guest`, which wait only on the first three models; `hv-svm`'s control
    blocks and exit layer; `svm-root-smoke`, after hv's speculation mitigations for AMD (no guest but hv's own test
    guests ran under SVM before them, 2026-12-04; they landed with the gate's proofs, #1878, #1879, #1890, and #1910;
    since the gate, #2044, a build without `test-root` runs the root under SVM, through the `svm-root` switch until
    #2439, and since then in every build, which picks SVM on AMD's and Hygon's processors and VMX on Intel's), with
    the root's NPT and shootdown flush, its SVM policies, hv's wiring by backend, `hvdrv`'s VMMCALL, since VMCALL
    raises #UD on AMD (a clarification of ABI v0), and T3's and T4's proofs over SVM; then a child's VP over SVM, with
    the child glue generic over the backend, T6's register split per backend, the children's NPTs, and a child's AMD
    view. `docs/architecture/svm-backend.md` ("Order and owners") names each piece's owner.
  - The bare-metal AMD run, for TLB behavior, the mitigations, and firmware's TOP_MEM2 override (#1540, #1543),
    is deferred to v2 (owner, 2026-12-18; #2073); the VT-x runs that M8's changes to shared code owe are recorded,
    not waited for.
- **Done when:**
  - hv passes `boot-smoke` through `svm-child-smoke` under QEMU TCG, in CI, and the scenarios that run children
    through DispatchVp, through `child-linux`, under nested SVM on the AMD development host's WHPX, with their
    results recorded (orchestrator, 2026-12-05, provisionally; §7.6); a manual run on AMD hardware checks TLB
    behavior. That run is deferred to v2, and unverified until then (#2073).
  - The SVM entry-check spec verifies.
  - hv's speculation mitigations for AMD are in, checked by WHPX runs on the AMD host and by the manual run on AMD
    hardware that already checks TLB behavior, since TCG can't test them (orchestrator, 2026-12-05). The manual
    run's check is deferred to v2 with it (#2073).

### 9.5 Future work (not scheduled)
- Device assignment to children: per-child IOMMU domains, plus interrupt remapping and posting.
- Windows 11 children: a vTPM and Secure Boot.
- The Intel server with serial / IPMI SOL.
- hv-scheduled dedicated cores, and Rust-enabled stock Azure Linux kernels.
- Save/restore, and isolated children that are unmapped from the root.

---

## 10. Risks and mitigations
- **The effort of maximal verification.** Mitigations: write the specs early, use a layered invariant, burn down
  the trusted list, set proof-performance budgets, and verify each module separately (`cargo verus focus`).
- **Verus/Rust coupling** (rolling releases, a pinned rustc). Mitigations: pin versions, bump them on a schedule,
  and keep verified crates free of nightly features.
- **WHPX nested VT-x is new (2026 QEMU work)** and may have gaps: APICv, VMCS shadowing, the preemption timer,
  `intel-iommu` under WHPX, reset handling. Mitigations: pin a known-good QEMU build, run the M0 probe gate, keep
  fallbacks (no APICv, an x2APIC ICR intercept), and use a bare-metal Linux KVM host if something essential is
  missing. *2026-12-01:* the gate passed; the gaps and their fallbacks are in §7.5.
- **QEMU build availability.** The newest Windows installer (11.1.0) predates the WHPX reset handling and the
  CPUID[0xD] fix. Mitigations: use the 11.2 build (installer `20261130` or later) or build master with MSYS2,
  and record the choice in `tools/versions.toml`. *2026-12-01:* the only 11.2 installer is incomplete, so the pin
  adds four files from 11.1.0 (§7.2) until a complete one ships.
- **Docker on Windows:** NTFS bind mounts are slow. Mitigation: keep kernel trees and build directories in named
  volumes; only artifacts cross over to Windows.
- **Image Customizer and Azure Linux 4:** Image Customizer 1.7.0-3 is built on Azure Linux 3.0, so Azure Linux 4
  inputs may need a newer release. Fallback: `dnf5 --installroot` plus `mkfs.ext4 -d`.
- **Rust-for-Linux gaps and the toolchain clash.**
  - The kernel's rustc (1.94.1) and Verus's rustc (1.100.0) differ.
  - The 6.18 Rust APIs may be missing pieces (`pin_user_pages`, mmap, MSI-X).
  - Out-of-tree Rust modules need the Rust build artifacts in `-devel` (§7.3).
  - Mitigations: in M0, build and load a real module skeleton against `kernel-hv`; compile `hv-abi` under both
    toolchains; keep a thin `unsafe` layer over `kernel::bindings`.
  - *2026-12-02:* `r4l-module-spike` found a small workaround for every gap, and the owner chose an out-of-tree
    module with a C file inside it (§7.3). If `kernel-hv-devel` stops carrying usable Rust artifacts, or `hvdrv`
    needs a kernel symbol that isn't exported to modules, the build goes back to the owner.
- **Maintaining `kernel-hv` on top of Azure Linux.** The stock kernel has `CONFIG_RUST` unset. Mitigations: limit
  the delta to a config overlay plus one small, upstream-bound patch for the root's IOAPIC (owner, 2026-12-02;
  §4.3), which is rebased on each pinned-kernel bump until upstream takes it; rebuild automatically on each Azure
  Linux kernel release; and propose `CONFIG_RUST=y` upstream.
- **Azure Linux is cloud- and server-focused**, so drivers and firmware for client hardware (Wi-Fi, display, input)
  may be missing on the test machine. Mitigations: enable them in the `kernel-hv` overlay, add `linux-firmware`
  where available, and fall back to the efifb/simpledrm console plus USB Ethernet.
- **OpenVMM fork drift.** Mitigations: isolate the work in `virt_hv`, rebase regularly, and upstream.
- **Bare-metal boots.**
  - Disabling Secure Boot or booting another OS changes TPM measurements, which can trigger disk-encryption
    recovery. It may also conflict with device policy.
  - Mitigations: boot hv only on the dedicated test machine, never on the development laptop (decided
    2026-12-01); confirm its policy first; keep the recovery key at hand; boot hv only from USB and never touch
    the internal disk.
- **Other hazards of client hardware**, if the test machine shares them with the development laptop:
  - Secure Boot must be off (signing comes later).
  - There's no serial port.
  - The P/E cores are hybrid: child CPUID must be normalized.
  - Firmware quirks: RMRRs, DMA after ExitBootServices.
  - TXT/SMX state affects VMXON (`IA32_FEATURE_CONTROL`).
- **No UEFI runtime for the root.** There are no efivars, and SMBIOS needs special handling (pass the EFI config
  tables with `efi=noruntime`, or copy the SMBIOS anchor). hvloader replaces Azure Linux's shim + GRUB path; the
  root disk keeps its ESP for recovery boots without hv.
- **NMI multiplexing:** NMIs carry no vector and can merge. Mitigations: mailbox acks and retries, NMI kicks only
  to CPUs that must invalidate immediately, re-injection of unexplained NMIs, and `nmi_watchdog=0` initially.
  Merged root perf NMIs are a documented limitation.
- **DMAR hiding:** the root no longer learns about RMRRs. Mitigations: mark every RMRR and copied ACPI region
  reserved in the e820 map, provide coherent root-owned RSDT/XSDT copies with fixed checksums, and validate every
  referenced pointer.

---

## 11. Open items and assumptions to verify

### 11.1 Decide with the user (resolved at kickoff, 2026-12-01, unless noted)
1. GitHub repository: public `nanvix/hv`.
2. Verus pin: the release `0.2026.11.29.f823b28` with Rust 1.100.0, bumped weekly.
3. Bare-metal testing: not on the development laptop. A dedicated test machine is to be provided.
4. Upstreaming `virt_hv` to OpenVMM and proposing `CONFIG_RUST=y` to Azure Linux: decide later. The OpenVMM
   fork is the existing `nanvix/openvmm`.
5. Still open, needed before M7: the user supplies the Windows Server 2025 evaluation ISO. Deferred to v2 with the
   Windows install (owner, 2026-12-18; #2069).
6. The design questions that the M0 todos raised (the isolation theorems, root-device DMA, lock bits, SMT,
   `/dev/hv`, the root's APIC mode, the QEMU pin, the hypercall convention, and the PR workflow): decided on
   2026-12-01 (§2.1, §2.2).
7. The design questions raised later that day (a child's MONITOR and MWAIT, `libhv`'s toolchains, the root's
   INIT and SIPI, the hv-abi details, the frame table, the hv-early and hardware-model details, and the minor
   ones), and the autonomous PR workflow: decided on 2026-12-01, all as recommended (§2.1, §2.2). From then on,
   the owner decides design questions only.
8. Settled on 2026-12-02 (§2.2): partition deletion takes only an empty child, `MapGpaPages` gets a large-page
   flag, writing a VP's TSC sets the partition's offset, CI verifies each crate on its own, one lock serializes the
   partition and memory calls in v0, the root may only enter S5, `TranslateGva` only reads, the Azure Linux
   images are accepted as built, a child can't pin a CPU in hv with an exception-delivery loop, ABI v0 is tagged,
   and CPUs affected by iTLB multihit back child large mappings with 4 KiB EPT entries (owner); children always
   intercept #AC and #DB, and the root uses x2APIC physical destination mode. `hvdrv` is an out-of-tree Rust
   module with a C file inside it, and it stays unsigned for now. `/dev/hv` gives each VMM one open file, with
   typed ioctls for whatever owns kernel resources or root frames, and an allowlisted pass-through for value-only
   calls. The child world switch issues IBPB in both directions, hides v0's unswitched features, and gives each
   child's VP a VPID of its own under VMX (`perf-hardening`; v0 gave all children one). `kernel-hv` carries one
   upstream-bound patch, so that Linux sets up the root's IOAPIC with a locked x2APIC and no interrupt remapping
   (owner).

### 11.2 Verify early (owner todo in parentheses)
- A QEMU 11.2 Windows build exists (installer `20261130` or later), or an MSYS2 build of master works
  (`dev-env-setup`). *Resolved 2026-12-01:* the `20261201` installer (11.2.0-rc0) runs with four files copied
  from 11.1.0, and it's pinned that way (§7.2). Pin the first complete 11.2 installer once it ships.
- The WHP feature is enabled, and QEMU can enable WHPX nested virtualization on this host
  (`dev-env-setup`, `nested-vmx-probe`). *Resolved:* yes, with QEMU's in-kernel APIC (`docs/nested-probe.md`).
- `-cpu host` under WHPX, and `intel-iommu` DMA remapping under WHPX, both work (`nested-vmx-probe`).
  *Resolved:* both work. `host` behaves like `max`, and 11.1.0 boots only with `host,-vmx`. A blocked DMA
  faults as it should. Interrupt remapping isn't available under WHPX (no split irqchip).
- Docker privileged containers can use loop devices (`dev-env-setup`). *Resolved:* yes; a privileged
  container of the build image attaches and detaches one (`setup-windows.ps1 -Check`).
- Image Customizer 1.7.0-3 accepts Azure Linux 4 base images, and the `minimal-os` OCI artifact can be fetched
  (`azurelinux-images`).
- Azure Linux 4 repos provide rustc 1.94.1, `rust-src`, and `bindgen-cli`, or rustup fallbacks work
  (`azurelinux-images`). *Resolved:* the repositories provide all three, plus clang/LLVM 21.1.8, and the build
  image installs and version-locks them (`docker/Dockerfile`).
- `kernel-hv-devel` can carry the Rust artifacts that out-of-tree modules need (`r4l-module-spike`). *Resolved
  2026-12-02:* it carries them (`rust/*.rmeta`, the proc-macro libraries, and the generated bindings), and an
  out-of-tree Rust module builds against it and loads on the root disk (§7.3, `docs/r4l-notes.md`).
- The Verus Windows release verifies and builds for `x86_64-unknown-none` and `x86_64-unknown-uefi`
  (`verus-toolchain-spike`). *Resolved:* yes, and the probe binaries for both targets run in QEMU
  (`docs/verification.md`).
- On the bare-metal test machine: the `IA32_FEATURE_CONTROL` bits, the TXT state, the DMAR/RMRR contents, the
  chipset lock bits, and whether firmware allows turning Secure Boot off (`baremetal-laptop`, with user approval).
  Deferred to v2 (owner, 2026-12-18), and unverified until then (#2053, #2111).

### 11.3 Inconsistencies and unspecified behavior (found 2026-12-01, not yet resolved)
`design-docs` found these while it wrote `docs/architecture/`. Each needs a decision, usually in the todo named.
- **The RSDP copy:** §4.2 builds root-owned copies of the RSDT and XSDT only, while `acpi-root-view` also copies
  the RSDP.
- **Unspecified behavior:**
  - physical INITs that arrive while a child runs (`world-switch`);
  - how mitigations are chosen per CPU model (`world-switch`).
- **Settled since:** a root frame maps into a child at most once (owner, 2026-12-01); child RAM is mapped
  write-back with the child's PAT in effect, except on a CPU without self-snoop, where hv ignores the child's PAT
  so that every access is write-back; the run page is two root pages that `CreateVp` registers; and an exhausted
  pool fails a call with `INSUFFICIENT_MEMORY` (or a withdrawal with `NO_RESOURCES`) (`docs/abi.md`). INIT and
  SIPI are hv-level signals on every platform, so bare metal has no wait-for-SIPI path (owner, 2026-12-01). The
  root's MADT copy drops the local APIC and local x2APIC structures of every processor that isn't a root vCPU,
  such as the SMT siblings that hv parks, and its list of root vCPUs is the one the ICR intercept uses
  (`docs/architecture/boot.md`). A root CPU that hv fails to start is the exception in v0: the MADT copy still
  lists it, but it runs no root vCPU, and the root's INIT and SIPI to it start nothing (#398), so Linux gives up
  on it after its start-up timeout. A rep call's time bound is a TSC deadline about 50 µs after the exit, or 1 ms
  under another hypervisor (2026-12-03) (`docs/architecture/hypercall-interface.md`, and §4.8). The root uses
  x2APIC physical destination mode, from `x2apic_phys`, which hv appends to its command line (2026-12-02, §4.3).
  hv uses VPIDs: each child's VP has one of its own under VMX (`perf-hardening`; v0's children shared one), with
  a per-CPU flush rule, and the root keeps its own (owner, 2026-12-02 and 2026-12-18, §4.4). An NMI that arrives
  while a child runs exits to hv, which owns the physical NMIs: hv serves the requests that its kicks carry, and an
  NMI that none explains becomes a pending virtual NMI of the root (2026-12-02, §4.3). The dispatch then goes on,
  unless hv owes the root something there, or another VP's TLB flush waits for the VP (#2892,
  `docs/architecture/partitions-and-world-switch.md`). hv never intercepts the root's WBINVD, on any platform,
  while INVD always exits and runs as WBINVD; the root's virtual MTRRs are partition-wide, one shadow, since Linux
  programs the same MTRRs on every CPU (`root-vmx`, §4.3). A root access to the hidden IOMMU registers, or to hv's
  frames, is an EPT violation, which resets the platform (owner, 2026-12-02, §4.3). hv zeroes every frame that
  returns to its pool before it reuses it or the root withdraws it, so withdrawn pages are zero (owner, 2026-12-02,
  §4.5).
- **Risk: no interrupt remapping.** Without it (`vtd-iommu` defers it, and WHPX can't offer it), any root device
  can forge interrupt messages, including NMIs, INITs, and SMIs, to any CPU.

---

## 12. References

**Verus and verified systems**
- Verus: <https://github.com/verus-lang/verus>. Releases are rolling; the pin's toolchain comes from
  `rust-toolchain.toml` at the release tag.
- cargo-verus internals and `[package.metadata.verus]`:
  <https://github.com/verus-lang/verus/blob/main/source/docs/CARGO-VERUS.md>
- `vstd` API docs: <https://verus-lang.github.io/verus/verusdoc/>; verusfmt:
  <https://github.com/verus-lang/verusfmt>
- VeriSMo (a `no_std` Verus security module; install and verification workflow): <https://github.com/microsoft/verismo>
- COCONUT-SVSM (Verus added to an existing codebase): <https://github.com/coconut-svsm/svsm>
- Atmosphere, SOSP '25 (a verified kernel in Rust + Verus): <https://mars-research.github.io/publications/>
- HyperEnclave page-table verification, ASPLOS '24: <https://dblp.org/rec/conf/asplos/DaiLSL0WJAESZNY24>

**QEMU and WHPX**
- WHPX documentation: <https://www.qemu.org/docs/master/system/whpx.html>
- WHPX source: <https://github.com/qemu/qemu/blob/master/target/i386/whpx/whpx-all.c>. The nested-virtualization
  enablement and the VMX capability-MSR handling are both here.
- Windows installers: <https://qemu.weilnetz.de/w64/>
- Third-party WHPX nested-virtualization findings (`hr=0x80370302`):
  <https://github.com/omacom/try-omarchy-windows/blob/master/docs/FINDINGS.md>
- Historical feature request: <https://gitlab.com/qemu-project/qemu/-/work_items/628>

**OpenVMM**
- <https://github.com/microsoft/openvmm>: the virt traits are in `vmm_core/virt`, alongside `virt_kvm`,
  `virt_mshv`, `virt_whp`, `virt_support_apic`, and `virt_support_x86emu`.
- User guide (backends, devices, firmware): <https://github.com/microsoft/openvmm/blob/main/Guide/src/user_guide/openvmm.md>

**Azure Linux**
- Repository: <https://github.com/microsoft/azurelinux>. The kernel config is at
  `specs/k/kernel/6.18-x86_64-azl.config`, with comps under `base/comps/kernel/`. The tooling is `azldev`.
- What's new in Azure Linux 4: <https://learn.microsoft.com/en-us/azure/azure-linux/whats-new-azure-linux-4>
- GA announcement: <https://techcommunity.microsoft.com/blog/LinuxandOpenSourceBlog/azure-linux-4-is-generally-available/4573381>
- Container images: <https://learn.microsoft.com/en-us/azure/azure-linux/container-images-overview>. MCR tag
  lists are at `https://mcr.microsoft.com/v2/<repo>/tags/list`.
- Image Customizer: <https://microsoft.github.io/azure-linux-image-tools/imagecustomizer/quick-start/quick-start.html>

**Rust for Linux**
- <https://rust-for-linux.com>, and LWN's "How to write Rust in the kernel": <https://lwn.net/Articles/1024202/>

**Specifications**
- Intel SDM Vol. 3: VMX, EPT, APIC, MTRR/PAT, SMX.
- Intel VT-d Architecture Specification.
- The ACPI and UEFI specifications.
- The Linux x86 boot protocol (`Documentation/arch/x86/boot.rst`).
- The Hyper-V Top-Level Functional Specification (TLFS).

---

## Appendix A. SQL to load the todos

Run this once in a fresh agent session. It targets the built-in `todos(id, title, description, status)` and
`todo_deps(todo_id, depends_on)` tables. The descriptions are short pointers; the details are in §9.4.

```sql
INSERT INTO todos (id, title, description) VALUES
('repo-scaffold','Scaffolding the hv repository','Create the git repo, Cargo workspace, layout, toolchain pins (Rust 1.100.0), MIT license and docs/PLAN.md. Details: docs/PLAN.md section 9.4.'),
('dev-env-setup','Setting up the Windows dev environment','Install and check QEMU for Windows with WHPX, the Windows Hypervisor Platform, Rust targets, Verus with Z3 and verusfmt, and Docker with privileged Linux containers. Details: docs/PLAN.md section 9.4.'),
('verus-toolchain-spike','Validating the Verus no_std pipeline','Prove cargo verus verify and build for a no_std plus alloc vstd crate on x86_64-unknown-none and x86_64-unknown-uefi; choose the pipeline. Details: docs/PLAN.md section 9.4.'),
('xtask-build-test','Building xtask build and test tooling','cargo xtask build, verify, test, qemu scenarios, rpms, images, openvmm, image, lint and trust-report, running natively on Windows. Details: docs/PLAN.md section 9.4.'),
('nested-vmx-probe','Probing nested VMX (hard gate)','HARD GATE for M2: a UEFI probe proving nested VT-x under QEMU/WHPX, with results in docs/nested-probe.md. Details: docs/PLAN.md section 9.4.'),
('design-docs','Writing architecture and threat-model docs','docs/architecture/ pages, threat-model.md, abi.md draft, testing.md, bare-metal.md and the TRUSTED.md template. Details: docs/PLAN.md section 9.4.'),
('spec-model','Defining hardware and abstract specs','hv-hwspec trusted hardware models and the hv-spec abstract model with theorem statements T1 to T10. Details: docs/PLAN.md section 9.4.'),
('ci-pipeline','Setting up CI pipelines','GitHub Actions on hosted runners: build, verify, tests and the trust-report gate on every PR; Linux artifacts when their inputs change and nightly. Details: docs/PLAN.md section 9.4.'),
('azurelinux-images','Building Azure Linux root and child images','Azure Linux 4 build container, kernel-hv RPMs with CONFIG_RUST=y, Image Customizer root disk and child images, minimal CI child. Details: docs/PLAN.md section 9.4.'),
('r4l-module-spike','Spiking the Rust-for-Linux module','Build and load a minimal Rust-for-Linux module against kernel-hv; compile hv-abi under both rustc versions; document gaps. Details: docs/PLAN.md section 9.4.'),
('openvmm-backend-spike','Spiking the OpenVMM virt_hv backend','Study the OpenVMM virt traits, build a virt_hv skeleton on a stub libhv, and write the ABI requirements for hv-abi-v0. Details: docs/PLAN.md section 9.4.'),
('uefi-loader','Building the hvloader UEFI app','hvloader.efi reads hv.toml, loads hv, kernel and initramfs, collects platform info, exits boot services and jumps to hv with BootInfo. Details: docs/PLAN.md section 9.4.'),
('hv-early','Bringing up hv entry and consoles','hv entry, consoles, GDT, TSS, IDT and exceptions, verified BootInfo validation and page tables, per-CPU data. Details: docs/PLAN.md section 9.4.'),
('frame-ownership','Verifying frame ownership and allocators','Verified frame ownership table and hv allocator with disjointness and conservation proofs. Details: docs/PLAN.md section 9.4.'),
('acpi-parse','Verifying ACPI parsing','Verified ACPI parsers with DMAR parsed first, fuzzing, and QEMU and real-hardware fixtures. Details: docs/PLAN.md section 9.4.'),
('smp-bringup','Bringing up SMP, timers and locks','APIC driver, TSC calibration, AP startup, verified spinlock and mailboxes, NMI kicks; boot-smoke and smp-smoke scenarios. Details: docs/PLAN.md section 9.4.'),
('virt-arch-abstraction','Defining the virtualization arch abstraction','Arch-neutral virtualization interface so the SVM backend slots in later. Details: docs/PLAN.md section 9.4.'),
('vmx-enable','Enabling VMX on all CPUs','VMX discovery and VMXON on every CPU, typed VMCS with verified VM-entry validity (T8). Details: docs/PLAN.md section 9.4.'),
('ept-manager','Verifying the EPT manager','Verified EPT map, unmap, protect and split with memory types, plus the verified invalidation protocol (T4). Details: docs/PLAN.md section 9.4.'),
('root-vmx','Virtualizing the root context','Root VMCS per CPU: identity EPT, LAPIC, NMI, MTRR and CPUID policies, INIT/SIPI state machine, exit handlers. Details: docs/PLAN.md section 9.4.'),
('root-test-payloads','Testing the root context with payloads','Bare-metal test payloads booted as the root; vmx-root-payloads scenario. Details: docs/PLAN.md section 9.4.'),
('linux-direct-boot','Booting root Linux directly','Verified Linux boot-protocol setup; boot the kernel-hv vmlinuz and initramfs as the root on all CPUs. Details: docs/PLAN.md section 9.4.'),
('acpi-root-view','Building the root ACPI view','Root-owned RSDP, RSDT and XSDT copies without DMAR, correct checksums, reserved e820 ranges. Details: docs/PLAN.md section 9.4.'),
('vtd-iommu','Verifying the VT-d IOMMU driver','Verified VT-d driver: root identity domain excluding hv frames, RMRRs, queued invalidation, fault reporting. Details: docs/PLAN.md section 9.4.'),
('root-linux-boot','Validating Azure Linux root boot','root-azurelinux and root-dma-isolation scenarios; CPU offline and online, reboot, poweroff. Details: docs/PLAN.md section 9.4.'),
('hv-abi-v0','Defining hypercall ABI v0','Zero-dependency hv-abi crate, ABI semantics spec in hv-spec, and docs/abi.md. Details: docs/PLAN.md section 9.4.'),
('guest-pt-walker','Verifying the guest page-table walker','Verified guest page-table walker for all paging modes, used for instruction fetch and TranslateGva. Details: docs/PLAN.md section 9.4.'),
('hypercall-core','Implementing the verified hypercall core','Verified hypercall dispatcher, partitions, deposits, GPA map and unmap, VP state and policies (T1 to T5, T7). Details: docs/PLAN.md section 9.4.'),
('world-switch','Implementing the root-dispatched world switch','DispatchVp, VP run-owner state machine, VMCS migration, state switching and mitigations (T6). Details: docs/PLAN.md section 9.4.'),
('hvdrv-module','Writing the hvdrv Rust-for-Linux module','hvdrv module and hvdrv-kmod RPM: /dev/hv, memory pinning, deposits, run loop. Details: docs/PLAN.md section 9.4.'),
('libhv-hvctl','Building libhv, hvctl and the test VMM','libhv, hvctl with systemd units, hv-testvmm, hv-tools RPM; child-payload scenario. Details: docs/PLAN.md section 9.4.'),
('openvmm-virt-hv','Adding the OpenVMM virt_hv backend','virt_hv backend in the OpenVMM fork, packaged as the openvmm-hv RPM. Details: docs/PLAN.md section 9.4.'),
('linux-child','Booting Linux child partitions','Minimal and Azure Linux 4 children via OpenVMM, SMP and concurrent; child-linux scenarios. Details: docs/PLAN.md section 9.4.'),
('child-tests','Testing Linux children and isolation','children-4x, lifecycle-churn, isolation-negative, stress and fault-isolation scenarios. Details: docs/PLAN.md section 9.4.'),
('vlapic-hv','Verifying the hv-resident vLAPIC','Verified vLAPIC inside hv, APICv when available, hv-ctl MSI-X notifications to the root. Details: docs/PLAN.md section 9.4.'),
('perf-hardening','Optimizing performance and hardening','Per-VP VPIDs, lazy VMCLEAR, MSR switch minimization, benchmarks versus KVM, SMT isolation, fuzzing. Details: docs/PLAN.md section 9.4.'),
('crash-diagnostics','Adding crash diagnostics','Persistent log, GOP panic screen, hvctl log, watchdog, MCE policy, counters. Details: docs/PLAN.md section 9.4.'),
('baremetal-laptop','Running hv on bare metal','USB image and bring-up on the bare-metal test machine; run Linux children on bare metal (user approval required). Details: docs/PLAN.md section 9.4.'),
('hyperv-enlightenments','Supporting Hyper-V enlightenments','Forward Hyper-V MSRs and hypercalls to the OpenVMM hv1 emulator first, then add verified fast paths in hv. Details: docs/PLAN.md section 9.4.'),
('windows-child','Booting Windows Server 2025 children','Windows Server 2025 children via OpenVMM UEFI and VMBus; windows-server scenario. Details: docs/PLAN.md section 9.4.'),
('svm-backend','Adding the AMD-V/SVM backend','AMD-V backend: VMCB, NPT, ASIDs, AMD-Vi, SVM entry-check spec. Details: docs/PLAN.md section 9.4.');

INSERT INTO todo_deps (todo_id, depends_on) VALUES
('verus-toolchain-spike','repo-scaffold'),('verus-toolchain-spike','dev-env-setup'),
('xtask-build-test','repo-scaffold'),
('nested-vmx-probe','dev-env-setup'),('nested-vmx-probe','xtask-build-test'),
('design-docs','repo-scaffold'),
('spec-model','verus-toolchain-spike'),('spec-model','design-docs'),
('ci-pipeline','xtask-build-test'),('ci-pipeline','verus-toolchain-spike'),
('azurelinux-images','dev-env-setup'),
('r4l-module-spike','azurelinux-images'),('r4l-module-spike','repo-scaffold'),
('openvmm-backend-spike','repo-scaffold'),('openvmm-backend-spike','design-docs'),
('uefi-loader','xtask-build-test'),
('hv-early','uefi-loader'),('hv-early','spec-model'),
('frame-ownership','spec-model'),
('acpi-parse','verus-toolchain-spike'),
('smp-bringup','hv-early'),('smp-bringup','acpi-parse'),('smp-bringup','frame-ownership'),
('virt-arch-abstraction','spec-model'),('virt-arch-abstraction','nested-vmx-probe'),
('vmx-enable','smp-bringup'),('vmx-enable','virt-arch-abstraction'),
('ept-manager','frame-ownership'),('ept-manager','spec-model'),
('root-vmx','vmx-enable'),('root-vmx','ept-manager'),
('root-test-payloads','root-vmx'),
('linux-direct-boot','root-vmx'),('linux-direct-boot','azurelinux-images'),
('acpi-root-view','acpi-parse'),('acpi-root-view','frame-ownership'),
('vtd-iommu','acpi-parse'),('vtd-iommu','ept-manager'),
('root-linux-boot','linux-direct-boot'),('root-linux-boot','acpi-root-view'),('root-linux-boot','vtd-iommu'),('root-linux-boot','root-test-payloads'),
('hv-abi-v0','design-docs'),('hv-abi-v0','spec-model'),('hv-abi-v0','openvmm-backend-spike'),
('guest-pt-walker','spec-model'),('guest-pt-walker','ept-manager'),
('hypercall-core','hv-abi-v0'),('hypercall-core','root-linux-boot'),('hypercall-core','ept-manager'),('hypercall-core','guest-pt-walker'),
('world-switch','hypercall-core'),
('hvdrv-module','hypercall-core'),('hvdrv-module','world-switch'),('hvdrv-module','r4l-module-spike'),
('libhv-hvctl','hvdrv-module'),('libhv-hvctl','hv-abi-v0'),
('openvmm-virt-hv','libhv-hvctl'),('openvmm-virt-hv','openvmm-backend-spike'),
('linux-child','openvmm-virt-hv'),
('child-tests','linux-child'),
('vlapic-hv','child-tests'),
('perf-hardening','child-tests'),
('crash-diagnostics','root-linux-boot'),
('baremetal-laptop','child-tests'),('baremetal-laptop','crash-diagnostics'),
('hyperv-enlightenments','linux-child'),('hyperv-enlightenments','vlapic-hv'),
('windows-child','hyperv-enlightenments'),('windows-child','child-tests'),
('svm-backend','virt-arch-abstraction');
```

Query for the ready set (pending todos whose dependencies are all done):

```sql
SELECT t.id, t.title FROM todos t
WHERE t.status = 'pending' AND NOT EXISTS (
  SELECT 1 FROM todo_deps td JOIN todos dep ON td.depends_on = dep.id
  WHERE td.todo_id = t.id AND dep.status != 'done');
```

