#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds hvdrv's test artifacts with the kernel's Rust toolchain (docs/hvdrv.md,
# "Testing"): hvdrv with the fake hv (tests/fake_hv.rs), checked as the module is,
# and the user-space test. The hvdrv-kmod build runs this script, so they keep
# building; tests/check.sh runs them on the root disk.
#
# Usage: build.sh <kernel-build-dir> <output-dir>
set -euo pipefail

kernel=$1
mkdir -p "$2/module"
out=$(readlink -f "$2")
src=$(readlink -f "$(dirname "$0")/..")
export RUSTUP_TOOLCHAIN=system

make -s -C "$kernel" M="$src" MO="$out/module" -j"${HV_JOBS:-8}" \
    KRUSTFLAGS="-Dwarnings --cfg hvdrv_fake" KCFLAGS=-Werror CLIPPY=1 modules
cp "$out/module/hvdrv.ko" "$src/tests/check.sh" "$out/"
clippy-driver --edition 2021 -O -Dwarnings "$src/tests/user/main.rs" -o "$out/hvdrv-test"
