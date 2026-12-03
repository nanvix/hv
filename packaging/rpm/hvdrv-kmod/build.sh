#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds hvdrv-kmod: hvdrv (root/hvdrv) for the kernel-hv in <kernel-rpm-dir>, with
# the kernel's Rust toolchain. The build checks hvdrv's formatting, treats warnings
# and the kernel's clippy lints as errors, and runs hvdrv's host unit tests.
#
# Usage: build.sh <kernel-rpm-dir> <rpm-output-dir>    (runs in the build container)
set -euo pipefail

kernel=$1
out=$2
here=$(dirname "$(readlink -f "$0")")
top=/cache/rpmbuild/hvdrv-kmod
jobs=${HV_JOBS:-8}

dnf5 -y -q install --setopt=install_weak_deps=False "$kernel"/kernel-hv-devel-[0-9]*.rpm
devel=kernel-hv-devel

rm -rf "$top"
mkdir -p "$top/SOURCES"
# hvdrv includes hv-abi through #[path], so the sources keep the repository's layout.
tar -C /src -czf "$top/SOURCES/hvdrv.tar.gz" root/hvdrv crates/hv-abi/src
cp "$here/hvdrv.conf" "$here/90-hvdrv.rules" "$top/SOURCES/"
rpmbuild -bb --define "_topdir $top" --define "_smp_build_ncpus $jobs" \
    --define "kver $(rpm -q --qf '%{VERSION}-%{RELEASE}.%{ARCH}' $devel)" \
    --define "krel $(rpm -q --qf '%{VERSION}_%{RELEASE}' $devel)" \
    "$here/hvdrv-kmod.spec"

mkdir -p "$out"
find "$top/RPMS" -name 'hvdrv-kmod-*.rpm' -exec cp -t "$out" {} +
