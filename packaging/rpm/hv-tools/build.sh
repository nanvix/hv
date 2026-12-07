#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds hv-tools: hvctl and hv-testvmm (root/hvctl, root/hv-testvmm; docs/hvctl.md), and
# hv-tools-tests: the child-payload scenario's payload, partition, and driver
# (tests/scenarios/child-payload.toml), and the bare-metal stick's runner, probe, root checks and
# child tests (root/hv-bm, root/hv-bm-probe; docs/bare-metal.md). Cargo builds them with the
# toolchain that rust-toolchain.toml pins, and rpmbuild packages what it built.
#
# Usage: build.sh <rpm-output-dir>    (runs in the build container)
set -euo pipefail

out=$1
here=$(dirname "$(readlink -f "$0")")
top=/cache/rpmbuild/hv-tools
jobs=${HV_JOBS:-8}

# /src is read-only, so Cargo's downloads and build directory live in the cache volume.
export CARGO_HOME=/cache/hv-tools/cargo CARGO_TARGET_DIR=/cache/hv-tools/target
cd /src
cargo build --locked --release -j "$jobs" -p hvctl -p hv-testvmm -p hv-bm -p hv-bm-probe
cargo build --locked --release -j "$jobs" -p child-payload -p fault-payload -p map-payload \
    -p probe-payload --target x86_64-unknown-none

rm -rf "$top"
mkdir -p "$top/SOURCES"
cp "$CARGO_TARGET_DIR"/release/{hvctl,hv-testvmm,hv-bm,hv-bm-probe} \
    root/hvctl/{hv-partition@.service,hv-tools.conf} \
    root/hv-bm/{hv-bm.service,root-checks.sh,hang.sh,child-test.sh} "$top/SOURCES/"
# hv-testvmm loads the payload's flat image, which starts at its first loadable byte.
llvm-objcopy -O binary "$CARGO_TARGET_DIR/x86_64-unknown-none/release/child-payload" \
    "$top/SOURCES/child-payload.bin"
cp tests/scenarios/child-payload/{partition.toml,driver.sh,hv-test-child-payload.service} \
    "$top/SOURCES/"
# The stick's child tests (root/hv-bm/child-test.sh): their scenarios' drivers, manifests, and
# payloads, as the scenarios lay them out on hv's ESP, with each driver named for its test. So a
# child test's scenario puts on hv's ESP only its driver, its directory's manifests, lib/hv-test.sh,
# and the payloads below, under hv-test/.
tree=$top/child-tests/esp/hv-test
mkdir -p "$tree/lib"
cp tests/scenarios/lib/hv-test.sh "$tree/lib/"
for test in lifecycle-churn child-triple-fault map-stress isolation-probes root-reboot-children; do
    cp "tests/scenarios/$test/driver.sh" "$tree/$test.sh"
    for manifest in "tests/scenarios/$test"/*.toml; do
        if [[ -e $tree/${manifest##*/} ]]; then
            echo "build.sh: two child tests have a ${manifest##*/}" >&2
            exit 1
        fi
        cp "$manifest" "$tree/"
    done
done
for payload in child-payload fault-payload map-payload probe-payload; do
    llvm-objcopy -O binary "$CARGO_TARGET_DIR/x86_64-unknown-none/release/$payload" \
        "$tree/$payload.bin"
done
tar -C "$top/child-tests" -cf "$top/SOURCES/child-tests.tar" esp
rpmbuild -bb --define "_topdir $top" "$here/hv-tools.spec"

mkdir -p "$out"
find "$top/RPMS" -name 'hv-tools-*.rpm' -exec cp -t "$out" {} +
