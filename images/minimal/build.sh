#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds the minimal direct-boot child for fast CI: a small kernel from the
# pinned kernel source RPM (x86_64_defconfig plus kernel.config) and an
# initramfs holding a static busybox and init.
#
# Usage: build.sh <srpm-nevr> <output-dir>    (runs in the build container,
# after rpms has fetched the source RPM)
set -euo pipefail

nevr=$1
out=$2
here=$(dirname "$(readlink -f "$0")")
work=/cache/minimal
jobs=${HV_JOBS:-8}

if [[ ! -f $work/source || $(<"$work/source") != "$nevr" ]]; then
    rm -rf "$work"
    mkdir -p "$work/linux"
    rpm2cpio "/cache/srpms/$nevr.src.rpm" \
        | cpio -i --quiet --to-stdout '*kernel-[0-9]*.tar.gz' \
        | tar -xz --strip-components=1 -C "$work/linux"
    echo "$nevr" > "$work/source"
fi

cd "$work/linux"
make -s x86_64_defconfig
scripts/kconfig/merge_config.sh -m .config "$here/kernel.config" >/dev/null
make -s olddefconfig
grep -E '^(# )?CONFIG_' "$here/kernel.config" | while read -r line; do
    grep -qxF "$line" .config || { echo "kernel.config: '$line' doesn't stick" >&2; exit 1; }
done
make -s -j"$jobs" bzImage

cat > "$work/initramfs.list" <<EOF
dir /dev 0755 0 0
nod /dev/console 0600 0 0 c 5 1
dir /proc 0755 0 0
dir /sys 0755 0 0
dir /bin 0755 0 0
file /bin/busybox /usr/sbin/busybox 0755 0 0
file /init $here/init 0755 0 0
EOF
rm -rf "$out"
mkdir -p "$out"
cp arch/x86/boot/bzImage "$out/vmlinuz"
usr/gen_init_cpio "$work/initramfs.list" | gzip -9 > "$out/initramfs.img"
