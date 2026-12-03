#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# cargo xtask rpms: builds hv's RPMs and publishes them as a local repository
# in /out/rpms (docker/README.md).
set -euo pipefail
source /src/docker/scripts/lib.sh

# build <package> <arguments...>: runs packaging/rpm/<package>/build.sh into
# /cache/rpms/<package>, unless its inputs and the image's packages are
# unchanged.
build() {
    local package=$1
    shift
    local dir=/cache/rpms/$package inputs
    inputs=$({
        echo "$@"
        rpm -qa | sort
        cd /src/packaging/rpm && find "$package" -type f -print0 | sort -z | xargs -0 sha256sum
    } | sha256sum)
    if [[ -f $dir/inputs.sha256 && $(<"$dir/inputs.sha256") == "$inputs" ]]; then
        echo "$package is up to date"
        return
    fi
    rm -rf "$dir"
    bash "/src/packaging/rpm/$package/build.sh" "$@" "$dir"
    echo "$inputs" > "$dir/inputs.sha256"
}

build kernel-hv "$(pin azurelinux kernel-srpm)"
# openvmm-hv builds from the third_party/openvmm submodule, which `cargo xtask rpms` checks is at
# the pinned commit, so the pins key its rebuilds.
build openvmm-hv "$(pin openvmm commit)" "$(pin openvmm rust-toolchain)" "$(pin openvmm mu-msvm)" \
    "$(pin openvmm mu-msvm-asset)" "$(pin openvmm mu-msvm-sha256)" "$(pin openvmm rpm-release)"
# hvdrv-kmod builds in seconds, so it's rebuilt every time, for that kernel-hv.
rm -rf /cache/rpms/hvdrv-kmod
bash /src/packaging/rpm/hvdrv-kmod/build.sh /cache/rpms/kernel-hv /cache/rpms/hvdrv-kmod
# hv-tools builds from the tree's Rust sources, which build() doesn't hash, so it's rebuilt every
# time too; Cargo's build directory in /cache/hv-tools keeps that quick.
rm -rf /cache/rpms/hv-tools
bash /src/packaging/rpm/hv-tools/build.sh /cache/rpms/hv-tools

rm -rf /out/rpms
mkdir -p /out/rpms
cp /cache/rpms/*/*.rpm /out/rpms/
createrepo_c --quiet /out/rpms
