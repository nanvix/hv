# docker: the Linux build image

hv's Linux-side artifacts (`kernel-hv` and the other RPMs, OpenVMM, and the Linux images) build
only inside this image, so every developer and CI job uses the same toolchains. `cargo xtask rpms`,
`cargo xtask images`, and `cargo xtask openvmm` drive it, as do `cargo xtask image usb`'s test-lab
options; the commands below are what xtask runs.

## The image

`docker/Dockerfile` starts from the pinned Azure Linux 4 core image and adds:

- the kernel's Rust toolchain from the Azure Linux repositories: `rustc` with `rust-src`, `cargo`,
  `rustfmt`, `clippy`, `bindgen-cli`, and clang/LLVM/lld. These packages are version-locked,
  because `kernel-hv` and every out-of-tree Rust module must use the identical `rustc` and
  `bindgen`;
- the `kernel-hv` build dependencies and the image tooling;
- rustup with the hv toolchain (`[rust]` in `tools/versions.toml`) and its bare-metal targets;
- OpenVMM's toolchain (`[openvmm] rust-toolchain`, rustup's minimal profile) and its build
  dependencies: `protoc` with the protobuf well-known types, and `pkg-config` for the
  distribution's OpenSSL. `PROTOC=/usr/bin/protoc` and `OPENSSL_NO_VENDOR=1` select them, as
  upstream's distribution build does.

rustup's default toolchain is the kernel's (`system`, linked to `/usr`). Inside a tree with a
`rust-toolchain.toml`, such as the repository at `/src`, rustup selects that file's toolchain, so
`cargo build` there uses the hv toolchain while kernel builds elsewhere get the kernel's `rustc`.
Kernel-side builds inside the repository tree (`hvdrv`) set `RUSTUP_TOOLCHAIN=system`. OpenVMM has
no `rust-toolchain.toml`, so `openvmm.sh` names its toolchain (`cargo +<version>`).

Every build argument is required and comes from `tools/versions.toml`:

| Build argument | `tools/versions.toml` key |
|---|---|
| `BUILD_IMAGE` | `azurelinux.build-image`, then `@`, then `azurelinux.build-image-digest` |
| `KERNEL_RUST` | `rust-kernel.toolchain` |
| `KERNEL_LLVM` | `rust-kernel.llvm` |
| `BINDGEN_CLI` | `rust-kernel.bindgen-cli` |
| `RUSTUP` | `azurelinux.rustup` |
| `RUSTUP_INIT_SHA256` | `azurelinux.rustup-init-sha256` |
| `RUST_TOOLCHAIN` | `rust.toolchain` |
| `OPENVMM_RUST_TOOLCHAIN` | `openvmm.rust-toolchain` |

The build context is `docker/` (the Dockerfile copies nothing). Tag the image
`hv-build:<hash>`, where `<hash>` is derived from the Dockerfile and the build-argument values, so a
pin change produces a new image. `<hash>` is the first 12 hex digits of the SHA-256 of the Dockerfile
followed by one `NAME=value` line per build argument, in the table's order. `cargo xtask build-image`
builds the image when that tag is missing, and prints the tag:

```powershell
docker build -t hv-build:<hash> `
  --build-arg BUILD_IMAGE=<build-image>@<build-image-digest> `
  --build-arg KERNEL_RUST=<toolchain> --build-arg KERNEL_LLVM=<llvm> `
  --build-arg BINDGEN_CLI=<bindgen-cli> --build-arg RUSTUP=<rustup> `
  --build-arg RUSTUP_INIT_SHA256=<rustup-init-sha256> --build-arg RUST_TOOLCHAIN=<toolchain> `
  --build-arg OPENVMM_RUST_TOOLCHAIN=<rust-toolchain> `
  docker
```

## The container contract

A command runs as `bash /src/docker/scripts/<command>.sh [arguments]` in a throwaway container
(`--rm`, name prefixed with `hv-`) of the image, with three mounts:

| Mount | Contents |
|---|---|
| `/src` | The repository, read-only. Scripts read their pins from `/src/tools/versions.toml` |
| `/cache` | A named Docker volume, `hv-cache-<checkout>`: one per checkout, never shared between concurrent builds, because the container is named after the checkout too and Docker refuses a second one with its name. It holds downloads, kernel and rpmbuild trees, and build directories, which stay off the slow NTFS bind mounts. With `HV_CACHE_DIR` set, xtask mounts that host directory instead: CI does, so that it can save the built RPMs between runs |
| `/out` | `<repo>/target/images`. Scripts copy only finished artifacts here |

`HV_JOBS` sets the build parallelism, and xtask always passes it: the caller's `HV_JOBS`, or else every CPU in CI
(where `CI` is set, as GitHub does) and 5 elsewhere, because the development host is shared. `<checkout>` is the
checkout directory's name and 8 hex digits of its path's SHA-256. xtask also holds the checkout's
`target/docker.lock` for the whole command, because `images` runs several containers in a row. A command exits
non-zero on failure.

```powershell
docker run --rm --name hv-build-<checkout> -e HV_JOBS=5 `
  -v <repo>:/src:ro -v hv-cache-<checkout>:/cache -v <repo>\target\images:/out `
  hv-build:<hash> bash /src/docker/scripts/<command>.sh
```

## Commands

### `rpms`

`rpms.sh` (`cargo xtask rpms`) builds each package in `packaging/rpm/` with its `build.sh`, then
publishes all the RPMs as a local repository in `/out/rpms` (`<repo>\target\images\rpms`).
`kernel-hv` is rebuilt only when its directory, its pinned source, or any package installed in the
image changes; delete `/cache/rpms/kernel-hv` to force a rebuild. So is `openvmm-hv`, whose pins are
OpenVMM's commit and toolchain, mu_msvm's release, and `rpm-release`: `cargo xtask rpms` first checks
that the `third_party/openvmm` submodule is at the pinned commit, without local changes or untracked
files. Its Cargo downloads and build directory
stay in `/cache/openvmm`, which `cargo xtask openvmm` shares, and mu_msvm's release asset in
`/cache/openvmm/mu_msvm`. `hvdrv-kmod` takes seconds, so
it's rebuilt every time, for that `kernel-hv`. So is `hv-tools`, because that check doesn't cover
its Rust sources; Cargo's downloads and build directory stay in `/cache/hv-tools`, so its rebuilds
are incremental. The rpmbuild trees stay in `/cache/rpmbuild`, including the debuginfo packages,
which aren't published.

| Package | Source | Outputs |
|---|---|---|
| `kernel-hv` | `azurelinux.kernel-srpm` | `kernel-hv`, `-core`, `-modules*`, and `-devel`, whose `/usr/src/kernels/<release>/rust/` holds the Rust artifacts for out-of-tree Rust modules |
| `hvdrv-kmod` | `root/hvdrv`, and the `crates/hv-abi` sources that it includes | `hvdrv-kmod`: hvdrv for that `kernel-hv` release, which loads at boot (docs/hvdrv.md). `hvdrv-kmod-tests`: `hvdrv-test`, hvdrv's user-space test, which the `hvdrv-stress` scenario runs |
| `openvmm-hv` | `third_party/openvmm` at `openvmm.commit`, built with `openvmm.rust-toolchain`; mu_msvm's release asset (`openvmm.mu-msvm`, `mu-msvm-asset`, `mu-msvm-sha256`) | `openvmm-hv`: `/usr/bin/openvmm`, with the `virt_hv` backend, and mu_msvm's UEFI firmware as `/usr/share/openvmm/MSVM.fd` (docs/openvmm-integration.md) |
| `hv-tools` | `root/hvctl`, `root/hv-testvmm`, `root/hv-bm` and `root/hv-bm-probe`, built with `rust.toolchain`; `tests/child-payload` and `tests/scenarios/child-payload/` | `hv-tools`: `hvctl`, `hv-testvmm`, `hv-partition@.service`, and a tmpfiles.d file that sets `transparent_hugepage/shmem_enabled` to `advise` (docs/hvctl.md). `hv-tools-tests`: the `child-payload` scenario's payload, partition, and driver, whose service runs only when the kernel's command line has `hv.test=child-payload`; and the bare-metal stick's runner, `hv-bm`, with `hv-bm.service`, which runs only when the command line has `hv.bm.stage`, and its test `probe` (docs/bare-metal.md) |

### `images`

The Image Customizer needs a privileged container (it attaches loop devices), so it can't run
inside the build container. `cargo xtask images` therefore runs three steps, after `rpms`:

1. `images.sh stage` in the build container: checks that `rpms` has run, fetches the pinned
   `minimal-os` base image from its registry into `/cache/images/base.vhdx`, checking every digest,
   generates the images' SSH key pair once, and stages `images/azurelinux/` in
   `/cache/images/config`.
2. The Image Customizer (`azurelinux.image-customizer`, pinned by digest), once for every
   `images/azurelinux/<name>.yaml`, into `/cache/images/<name>.raw`. It sees only the cache volume
   and installs `kernel-hv` from `/cache/rpms`, or from `/cache/images/rpms` with `--rpms` (it
   indexes that directory in place, so it must be writable). Its container takes the build
   container's name, so no other build of the checkout runs meanwhile, and its telemetry is off.
   On a Linux host, it also gets the host's `/dev` (`-v /dev:/dev`, as the Image Customizer's
   documentation runs it): a privileged container's `/dev` holds the host's devices as they were
   when it started, so the partitions of the loop devices that it attaches would never show
   there. Docker Desktop's builds find them without it:

   ```powershell
   docker run --rm --privileged --name hv-build-<checkout> -v hv-cache-<checkout>:/cache `
     <image-customizer>@<image-customizer-digest> --build-dir /build `
     --image-file /cache/images/base.vhdx --config-file /cache/images/config/<name>.yaml `
     --rpm-source /cache/rpms --output-image-format raw --output-image-file /cache/images/<name>.raw `
     --disable-telemetry
   ```

   On Ubuntu 26.04 hosts, AppArmor's profile for `lsblk` doesn't let it read loop devices, and it
   confines the Image Customizer's `lsblk` too, which then finds no partitions on the loop device
   that it attaches and times out ([azure-linux-image-tools#953](https://github.com/microsoft/azure-linux-image-tools/issues/953)).
   Until the profile changes, its local override can let it read them, as the issue suggests;
   `cargo xtask images` points here when the Image Customizer fails on a host whose profile lacks
   the override:

   ```sh
   sudo sh -c 'printf "/dev/loop@{int} rk,\n/dev/loop@{int}p@{int} rk,\n" >> /etc/apparmor.d/local/lsblk; apparmor_parser -r /etc/apparmor.d/lsblk'
   ```

3. `images.sh finish` in the build container: checks the images, builds the minimal child, and
   publishes them to `/out`. The minimal child's kernel comes from the pinned kernel source RPM,
   which `rpms` fetches into `/cache/srpms`; when it isn't there, `images` fetches and checks it
   the same way.

Its options let a build without `rpms`, such as CI's KVM lane, take the RPMs and the minimal
child from another build, such as the `linux-artifacts` workflow's artifact (docs/ci.md):

| Option | Effect |
|---|---|
| `--rpms <dir>` | The Image Customizer installs hv's packages from the RPMs in `<dir>`, such as the artifact's `rpms\` as-is, `repodata\` included, instead of from `/cache/rpms`, so `stage` doesn't check that `rpms` has run: `images` checks that `<dir>` holds RPMs. `stage` sees `<dir>` read-only as `/rpms` and copies its `*.rpm` into a fresh `/cache/images/rpms`, which the Image Customizer indexes in place, so `<dir>` stays untouched |
| `--minimal <dir>` | `finish` removes the old `minimal\`, which the container's root may own, instead of building the minimal child, and `images` then publishes `<dir>`'s `vmlinuz` and `initramfs.img` as `minimal\`. It reads them before the build, so `<dir>` may be `minimal\` itself |
| `--minimal-only` | Builds only the minimal child, into `minimal\`, without the base image or the Image Customizer, so that a build of the RPMs can publish the child with them |

| Output (`<repo>\target\images`) | Contents |
|---|---|
| `root.raw` | The root disk: GPT with an ESP (shim and GRUB) and an ext4 root with `kernel-hv` |
| `root-boot\` | The root's `vmlinuz`, `initramfs.img`, and kernel `config` and `release`, plus `cmdline`: the disk's own command line, with `root=PARTUUID=…`. These go on the hv ESP |
| `child.raw` | An Azure Linux 4 child's disk, with the stock kernel, booted through UEFI |
| `minimal\` | The minimal direct-boot child's `vmlinuz` and `initramfs.img` (`images/minimal/`) |
| `ssh\` | The SSH key pair that the images authorize for root |

The root's serial console is COM2 (`ttyS1`, with root logged in automatically), because COM1
belongs to hv. The children's console is their COM1.

### `image usb`'s test-lab options

`cargo xtask image usb` lays the USB image out on the host, from `root.raw` and `root-boot\`
(docs/linux-images.md). Only its test-lab options need the build container, where `usb.sh` edits
the root partition of the image before xtask publishes it as `usb.raw` (docs/bare-metal.md):

| Option | `usb.sh` | Effect in the root |
|---|---|---|
| `--autologin-tty1` | `--autologin-tty1` | A `getty@tty1` drop-in logs root in on the display's console, as on COM2 |
| `--ssh-key <file>` | `--ssh-key <copy in /out>` | The file's OpenSSH public keys join root's `authorized_keys`, after the build's own key |

`usb.sh` writes with `debugfs`, opening the partition at its offset in the disk, reads every change
back, and checks the partition with `e2fsck -n`. It stages its files in `/cache/usb`.

### `openvmm`

`openvmm.sh` (`cargo xtask openvmm`) builds `openvmm` from the `third_party/openvmm` submodule
for `x86_64-unknown-linux-gnu`, in OpenVMM's release profile, with its default features and the
`virt_hv` backend (`--features virt_hv`), through `packaging/rpm/openvmm-hv/build-openvmm.sh`, as
the `openvmm-hv` RPM does. It copies the stripped binary to `/out/openvmm` and, as upstream's build
does, its debug info to `/out/openvmm.dbg`. Cargo's home and target directory live in
`/cache/openvmm`. `cargo xtask openvmm` builds whatever the submodule holds, and says so when that
isn't `openvmm.commit` without local changes or untracked files.

### `fuzz`

`fuzz.sh` (`cargo xtask fuzz <target>`) builds a fuzz target from `fuzz/` with cargo-fuzz, with
debug assertions and AddressSanitizer, and runs it for `--time` seconds (60 by default), with the
libFuzzer flags that `[package.metadata.flags]` in `fuzz/Cargo.toml` gives the target, such as
`-max_len` or `-timeout`; xtask refuses those that `fuzz.sh` sets, for the time, the mode, and
where inputs go. The nightly toolchain and cargo-fuzz that `[fuzz]` pins install once into
`/cache/fuzz`, which also holds Cargo's home, the build, and each target's corpus,
`/cache/fuzz/corpus/<target>`, which grows from run to run. libFuzzer also reads the seeds in
`fuzz/corpus/<target>/` in place, and a copy of the files elsewhere that `[package.metadata.seeds]`
names for the target, in `/cache/fuzz/seeds/<target>`. An input that crashes the target, leaks,
times out, or runs out of memory lands in `/out/fuzz/<target>/`
(`<repo>\target\images\fuzz\<target>`), and the command fails. `cargo xtask fuzz <target> --tmin
<artifact>` then minimizes one into `minimized-<name>` beside it, for `--time` seconds and with the
same flags. `cargo xtask fuzz --list` lists the targets.