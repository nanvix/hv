#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds the hv-spike module against kernel-hv-devel and lints it with the kernel's
# clippy; builds its user-space test with hv's toolchain; and runs hv-abi's tests
# under the kernel's rustc and hv's (docs/r4l-notes.md). Runs in the build
# container (docker/README.md), with the kernel-hv repository at /rpms:
#
#   docker run --rm -v <repo>:/src:ro -v <repo>/target/images/rpms:/rpms:ro \
#     -v <out>:/out hv-build:<hash> bash /src/root/hvdrv-spike/build.sh
#
# Outputs in /out: hv_spike.ko and hv-spike-test.
set -euo pipefail
source /src/docker/scripts/lib.sh

src=/src/root/hvdrv-spike
jobs=${HV_JOBS:-8}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Kernel-side builds use the kernel's rustc (rustup's default in the image),
# whatever toolchain the repository pins.
export RUSTUP_TOOLCHAIN=system
hv_rust=$(pin rust toolchain)

dnf5 -y -q install --setopt=install_weak_deps=False /rpms/kernel-hv-devel-[0-9]*.rpm
release=$(rpm -q --qf '%{VERSION}-%{RELEASE}.%{ARCH}' kernel-hv-devel)
kernel=/usr/src/kernels/$release
echo "kernel-hv-devel $release; $(rustc --version); $(rustup run "$hv_rust" rustc --version)"

echo "== Formatting"
rustfmt --check --edition 2021 --style-edition 2024 "$src"/*.rs
rustup run "$hv_rust" rustfmt --check --edition 2024 "$src"/tests/*.rs

echo "== The module, with warnings as errors, then the kernel's clippy"
mkdir -p "$tmp/module" "$tmp/clippy"
make -s -C "$kernel" M="$src" MO="$tmp/module" -j"$jobs" KRUSTFLAGS=-Dwarnings \
    KCFLAGS=-Werror modules
make -s -C "$kernel" M="$src" MO="$tmp/clippy" -j"$jobs" KRUSTFLAGS=-Dwarnings \
    KCFLAGS=-Werror CLIPPY=1 modules
modinfo -F vermagic "$tmp/module/hv_spike.ko"

echo "== hv-abi's tests: the kernel's rustc (editions 2021 and 2024), then $hv_rust"
for edition in 2021 2024; do
    rustc --edition "$edition" --test -Dwarnings /src/crates/hv-abi/src/lib.rs \
        -o "$tmp/hv-abi-$edition"
    "$tmp/hv-abi-$edition" -q
done
rustup run "$hv_rust" rustc --edition 2024 --test -Dwarnings \
    /src/crates/hv-abi/src/lib.rs -o "$tmp/hv-abi-hv"
"$tmp/hv-abi-hv" -q

echo "== The user-space test, with $hv_rust"
rustup run "$hv_rust" rustc --edition 2024 --crate-type rlib --crate-name hv_abi -O \
    -Dwarnings /src/crates/hv-abi/src/lib.rs --out-dir "$tmp/test"
rustup run "$hv_rust" clippy-driver --edition 2024 -O -Dwarnings \
    --extern hv_abi="$tmp/test/libhv_abi.rlib" "$src/tests/roundtrip.rs" \
    -o "$tmp/hv-spike-test"

cp "$tmp/module/hv_spike.ko" "$tmp/hv-spike-test" /out/
echo "Built /out/hv_spike.ko and /out/hv-spike-test"
