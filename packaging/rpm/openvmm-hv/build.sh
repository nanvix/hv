#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds openvmm-hv: OpenVMM from the third_party/openvmm submodule (build-openvmm.sh), with the
# UEFI firmware for OpenVMM's UEFI children, mu_msvm's MSVM.fd from its pinned release
# (docs/openvmm-integration.md). rpmbuild packages them.
#
# Usage: build.sh <openvmm-commit> <rust-toolchain> <mu-msvm-version> <mu-msvm-asset> \
#            <mu-msvm-sha256> <rpm-release> <rpm-output-dir>    (runs in the build container)
set -euo pipefail

commit=$1
toolchain=$2
msvm=$3
asset=$4
digest=$5
release=$6
out=$7
here=$(dirname "$(readlink -f "$0")")
top=/cache/rpmbuild/openvmm-hv

rm -rf "$top"
mkdir -p "$top/SOURCES"
bash "$here/build-openvmm.sh" "$toolchain" "$top/SOURCES"

# The release asset, downloaded once per version into the cache volume, and checked each time.
firmware=/cache/openvmm/mu_msvm/$msvm/$asset
if [[ ! -f $firmware ]] || ! echo "$digest  $firmware" | sha256sum -c --quiet - 2>/dev/null; then
    mkdir -p "$(dirname "$firmware")"
    curl -fsSL -o "$firmware" \
        "https://github.com/microsoft/mu_msvm/releases/download/v$msvm/$asset"
    echo "$digest  $firmware" | sha256sum -c --quiet -
fi
tar -xzf "$firmware" -C "$top/SOURCES" --strip-components=1 FV/MSVM.fd

# The licenses' copies get plain modes: files from a Windows checkout look executable.
install -m 0644 /src/third_party/openvmm/LICENSE "$top/SOURCES/openvmm-LICENSE"
install -m 0644 "$here/mu_msvm-LICENSE" "$top/SOURCES/"
# OpenVMM's canonical version, which its workspace's manifest holds.
version=$(python3 -c 'import sys, tomllib
with open(sys.argv[1], "rb") as f:
    print(tomllib.load(f)["workspace"]["package"]["version"])' /src/third_party/openvmm/Cargo.toml)
rpmbuild -bb --define "_topdir $top" --define "openvmm_version $version" \
    --define "openvmm_release $release" --define "openvmm_commit ${commit:0:12}" \
    --define "mu_msvm_version $msvm" "$here/openvmm-hv.spec"

mkdir -p "$out"
find "$top/RPMS" -name 'openvmm-hv-*.rpm' -exec cp -t "$out" {} +
