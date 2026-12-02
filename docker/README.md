# docker: the Linux build image

hv's Linux-side artifacts (`kernel-hv` and the other RPMs, OpenVMM, and the Linux images) build
only inside this image, so every developer and CI job uses the same toolchains. `cargo xtask rpms`,
`cargo xtask images`, and `cargo xtask openvmm` drive it; the commands below are what xtask runs.

## The image

`docker/Dockerfile` starts from the pinned Azure Linux 4 core image and adds:

- the kernel's Rust toolchain from the Azure Linux repositories: `rustc` with `rust-src`, `cargo`,
  `rustfmt`, `clippy`, `bindgen-cli`, and clang/LLVM/lld. These packages are version-locked,
  because `kernel-hv` and every out-of-tree Rust module must use the identical `rustc` and
  `bindgen`;
- the `kernel-hv` build dependencies and the image tooling;
- rustup with the hv toolchain (`[rust]` in `tools/versions.toml`) and its bare-metal targets.

rustup's default toolchain is the kernel's (`system`, linked to `/usr`). Inside a tree with a
`rust-toolchain.toml`, such as the repository at `/src`, rustup selects that file's toolchain, so
`cargo build` there uses the hv toolchain while kernel builds elsewhere get the kernel's `rustc`.
Kernel-side builds inside the repository tree (`hvdrv`) set `RUSTUP_TOOLCHAIN=system`.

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

The build context is `docker/` (the Dockerfile copies nothing). Tag the image
`hv-build:<hash>`, where `<hash>` is derived from the Dockerfile and the build-argument values, so a
pin change produces a new image:

```powershell
docker build -t hv-build:<hash> `
  --build-arg BUILD_IMAGE=<build-image>@<build-image-digest> `
  --build-arg KERNEL_RUST=<toolchain> --build-arg KERNEL_LLVM=<llvm> `
  --build-arg BINDGEN_CLI=<bindgen-cli> --build-arg RUSTUP=<rustup> `
  --build-arg RUSTUP_INIT_SHA256=<rustup-init-sha256> --build-arg RUST_TOOLCHAIN=<toolchain> `
  docker
```

## The container contract

A command runs as `bash /src/docker/scripts/<command>.sh [arguments]` in a throwaway container
(`--rm`, name prefixed with `hv-`) of the image, with three mounts:

| Mount | Contents |
|---|---|
| `/src` | The repository, read-only. Scripts read their pins from `/src/tools/versions.toml` |
| `/cache` | A named Docker volume, `hv-cache-<checkout>`: one per checkout, never shared between concurrent builds. It holds downloads, kernel and rpmbuild trees, and build directories, which stay off the slow NTFS bind mounts |
| `/out` | `<repo>/target/images`. Scripts copy only finished artifacts here |

`HV_JOBS` sets the build parallelism (default 8, because the build machine is shared). A command
exits non-zero on failure.

```powershell
docker run --rm --name hv-build-<command> -e HV_JOBS=8 `
  -v <repo>:/src:ro -v hv-cache-<checkout>:/cache -v <repo>\target\images:/out `
  hv-build:<hash> bash /src/docker/scripts/<command>.sh
```

## `rpms`

`rpms.sh` builds each package in `packaging/rpm/` with its `build.sh`, then publishes all the RPMs
as a local repository in `/out/rpms` (`<repo>\target\images\rpms`). A package is rebuilt only when
its directory, its pinned source, or any package installed in the image changes; delete
`/cache/rpms/<package>` to force a rebuild. The rpmbuild trees stay in `/cache/rpmbuild`, including
the debuginfo packages, which aren't published.

| Package | Source | Outputs |
|---|---|---|
| `kernel-hv` | `azurelinux.kernel-srpm` | `kernel-hv`, `-core`, `-modules*`, and `-devel`, whose `/usr/src/kernels/<release>/rust/` holds the Rust artifacts for out-of-tree Rust modules |
