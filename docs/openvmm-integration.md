# OpenVMM integration

How OpenVMM runs child partitions on hv through a new `virt_hv` backend, and what that requires
from hv. These are the findings of `openvmm-backend-spike` (PLAN §9.4) and the input to
`hv-abi-v0`. Requirements are stated at the semantic level; `hv-abi-v0` fixes the encodings in
`docs/abi.md`.

OpenVMM paths below are relative to the OpenVMM tree at the pinned upstream commit (§1).

## 1. The fork

| Item | Value |
|---|---|
| Fork | [`nanvix/openvmm`](https://github.com/nanvix/openvmm) (public), branch `hv/main` |
| Upstream base | `microsoft/openvmm` `main` at `0f1f0f08d3010e83a1e102f59b67dc032dde3088` (2026-12-01) |
| Submodule | `third_party/openvmm` in hv, pinned to a commit on `hv/main` |
| Pins | `[openvmm]` in `tools/versions.toml`: the submodule commit and the upstream base |

`hv/main` starts at the upstream commit, not at `nanvix/openvmm`'s `main`. That `main` has diverged
from upstream (319 commits ahead and 339 behind; merge base from 2026-10-16) and carries
Nanvix's microVM, snapshot, and time-ABI work, which changes the `virt` traits that `virt_hv`
implements. hv needs none of it, and an upstream base keeps `hv/main` equal to "upstream plus hv's
commits", which is what a future upstreaming proposal needs.

**Working in the fork:**
- hv's work happens on `hv/<topic>` branches, through pull requests against `hv/main` that the
  owner reviews and merges with merge commits. Nothing in hv's work touches `nanvix/openvmm`'s
  `main` or other branches.
- hv's code stays in new crates (`vm/libhv` while it's a stub, then hv's `root/libhv`;
  `vmm_core/virt_hv`) plus small registration hunks in `openvmm/hypervisor_resources`,
  `openvmm/openvmm_hypervisors`, `openvmm/openvmm_resources`, and `openvmm/openvmm`'s features.
  This keeps upstream syncs free of conflicts.
- New files carry hv's copyright header. OpenVMM's `xtask fmt` license check accepts non-Microsoft
  headers in Rust files but not in `Cargo.toml` files; that is settled if `virt_hv` is upstreamed.
- Upstream's pull-request workflows run only for `main` and `release/*`, so pull requests against
  `hv/main` don't start OpenVMM's CI. hv's CI builds the submodule (the fork is public, so the
  checkout needs no token).

**Syncing with upstream:**
- Never rewrite `hv/main`: hv commits reference its commits through the submodule, so a rewrite
  would orphan old pins. Syncs are merges.
- A sync is a pull request from `hv/sync-<date>` that merges an upstream commit into `hv/main`,
  fixes `virt_hv` for any `virt` trait changes, and builds OpenVMM in hv's build image. The
  matching hv pull request bumps the submodule and both `[openvmm]` pins.
- Sync monthly, and also when hv needs an upstream fix. Each sync also adopts upstream's Rust
  toolchain (§3).

## 2. How OpenVMM drives a backend

A backend implements the `virt` traits (`vmm_core/virt/src/generic.rs`,
`vmm_core/virt/src/x86/`). OpenVMM selects it through a probe and a resource resolver, and its
worker then drives the traits in this order:

| Step | Trait (method) | What `virt_hv` does | hv mechanism |
|---|---|---|---|
| 1 | `Hypervisor::new_partition` | Rejects isolation and VTL2; reads the CPUID that hv supports; creates the partition | `GetSupportedCpuid`, `CreatePartition` |
| 2 | `ProtoPartition::build` | Merges hv's CPUID, the VMM's overrides, and the topology leaves; derives `PartitionCapabilities`; pushes each VP's CPUID; creates the VPs and their run pages; finalizes | `SetVpCpuid`, `CreateVp`, `FinalizePartition` |
| 3 | `PartitionMemoryMap::map_range` / `unmap_range` | Maps the VMM's guest-RAM mappings into the child | hvdrv pins; `MapGpaPages`, `UnmapGpaPages` |
| 4 | `BindProcessor::bind` | Runs on the VP's own thread; installs the kick signal handler | none |
| 5 | `Processor::run_vp` | The dispatch loop: APIC scan, event injection, dispatch, exit handling | `DispatchVp`, the run page |
| 6 | `Partition::request_yield`, `X86Partition`, `IoApicRouting`, `request_msi` | Kicks a VP; routes interrupts into the user-mode APIC | a signal to the VP's thread |
| 7 | `AccessVpState`, `AccessVmState` | Save, restore, reset, INIT, the debugger | `Get/SetVpRegisters`, `Get/SetVpState` |
| 8 | `Hv1` | Reference time and the synic, for VMBus | forwarded VMCALLs and synthetic MSRs |

`openvmm/openvmm_core/src/partition.rs` (`HvlitePartition`) is the full set of bounds a backend's
partition must meet: `Partition + X86Partition + PartitionMemoryMapper + PartitionAccessState`,
plus `Inspect + Send + Sync`.

### What `virt_hv` borrows from each backend

| Concern | `virt_kvm` | `virt_mshv` | `virt_whp` (user-mode APIC mode) | `virt_hv` |
|---|---|---|---|---|
| Run call | `KVM_RUN` on a `kvm_run` page | `MSHV_RUN_VP`, returns a TLFS message | `WHvRunVirtualProcessor` | `DispatchVp` through hvdrv, with a run page |
| Exit format | `kvm_run` union | TLFS `HV_MESSAGE` | WHP exit context | TLFS `HV_MESSAGE` in the run page |
| Registers on exit | `KVM_GET_REGS` | register page with dirty bits | `WHvGetVirtualProcessorRegisters` | register page with dirty bits |
| Kick | `SIGRTMIN` and `immediate_exit` | `SIGRTMIN` only | `WHvCancelRunVirtualProcessor` | `SIGRTMIN` and `immediate_exit` |
| Local APIC | in the kernel | in the hypervisor | `virt_support_apic` in the VMM | `virt_support_apic` in the VMM, then hv's vLAPIC |
| HV#1 interface | in the kernel | in the hypervisor | `hv1_emulator` in the VMM | `hv1_emulator` in the VMM, then fast paths in hv |
| VP state | KVM ioctls | TLFS register names | WHP register names | TLFS register names |

So `virt_hv` takes the run page and the kick from `virt_kvm`, the message and register-page
formats from `virt_mshv`, and the user-mode APIC and HV#1 emulation from `virt_whp`. Making hv's
formats TLFS-compatible lets `virt_hv` reuse `virt_mshv`'s exit decoding and `virt`'s
`HvRegisterState` conversions unchanged.

### The skeleton

The spike's skeleton is on the fork's
[`hv/virt-hv-spike`](https://github.com/nanvix/openvmm/tree/hv/virt-hv-spike) branch, which isn't
proposed for `hv/main`: a `libhv` stub (`vm/libhv`) with the API that this document proposes, a `virt_hv`
crate (`vmm_core/virt_hv`), and the registration hunks (an `openvmm` feature `virt_hv`, and a
probe and resource named `hv`). OpenVMM builds with it for `x86_64-unknown-linux-gnu` in an Azure
Linux 4 container (§3), so `virt_hv` meets `openvmm_core`'s backend bounds, and
`openvmm --hypervisor hv` selects it (and fails cleanly without `/dev/hv`). It's spike code:
`openvmm-virt-hv` rebuilds `virt_hv` on hv's real `libhv` once `hv-abi-v0` exists.

## 3. Build requirements

| Requirement | At the pinned commit |
|---|---|
| Rust | 1.97.1, pinned in `flowey/flowey_lib_hvlite/src/cfg_rustup_version.rs` (OpenVMM has no `rust-toolchain.toml`); workspace `rust-version` 1.97, edition 2024 |
| Packages (Azure Linux 4) | `gcc`, `glibc-devel`, `binutils`, `kernel-headers`, `openssl-devel`, `pkgconf-pkg-config`, `protobuf-compiler`, `protobuf-devel`, `perl`, `make`, `git` |
| `protoc` | Needed by every `virt` crate (`pci_core` pulls in `tdisp_proto`), and `mesh_rpc` also needs the well-known types from `protobuf-devel`. `.cargo/config.toml` points `PROTOC` at `.packages/`, which `cargo xflowey restore-packages` fills; set `PROTOC=/usr/bin/protoc` to use the distribution's 3.19.6 instead |
| OpenSSL | The system one: `OPENSSL_NO_VENDOR=1`, as upstream's distribution build does (`flowey/flowey_lib_hvlite/src/_jobs/check_distro_build.rs`) |
| Target | `x86_64-unknown-linux-gnu` (glibc 2.42 on Azure Linux 4) |

hv's build image (`docker/Dockerfile`) has `protobuf-compiler`, `protobuf-devel`, and OpenVMM's
toolchain, with `PROTOC` and `OPENSSL_NO_VENDOR` set as above. `docker/scripts/openvmm.sh`, behind
`cargo xtask openvmm`, builds OpenVMM there (`docker/README.md`).

The spike built in a container of `mcr.microsoft.com/azurelinux/core:4-2026113001` with rustup,
named volumes for `CARGO_HOME`, `RUSTUP_HOME`, and the target directory, and `-j 8`. A cold
build of `openvmm` took about six minutes:

```sh
export PROTOC=/usr/bin/protoc OPENSSL_NO_VENDOR=1
cargo +1.97.1 build -j 8 --target x86_64-unknown-linux-gnu -p virt_hv
cargo +1.97.1 build -j 8 --target x86_64-unknown-linux-gnu -p openvmm \
  --no-default-features --features virt_hv,virt_kvm
```
