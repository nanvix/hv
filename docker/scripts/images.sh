#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# cargo xtask images: builds the Linux images (docker/README.md). Image
# Customizer can't run in this container, so the build is split in two steps
# around its runs:
#   images.sh stage [--external-rpms]   fetch the base image and stage the
#                                       configurations; the RPMs come from
#                                       /cache/rpms, or from images --rpms,
#                                       which stage copies from /rpms
#   images.sh finish [--no-minimal]     publish the disks, the root's boot
#                                       files, and the minimal child to /out;
#                                       images --minimal publishes that child
#   images.sh minimal                   build only the minimal child, into
#                                       /out/minimal (images --minimal-only)
set -euo pipefail
source /src/docker/scripts/lib.sh

images=/cache/images

# fetch <reference> <manifest-digest> <file>: downloads the disk image in an
# Azure Linux OCI artifact from its registry, checking every digest.
fetch() {
    local registry=${1%%/*} repository=${1#*/} manifest=$3.manifest layer
    repository=${repository%:*}
    curl -fsSL -H 'Accept: application/vnd.oci.image.manifest.v1+json' -o "$manifest" \
        "https://$registry/v2/$repository/manifests/$2"
    echo "${2#sha256:}  $manifest" | sha256sum -c --quiet -
    layer=$(jq -r '.layers[] | select(.annotations["org.opencontainers.image.title"]
        == "image.vhdx.xz") | .digest' "$manifest")
    curl -fsSL -o "$3.xz" "https://$registry/v2/$repository/blobs/$layer"
    echo "${layer#sha256:}  $3.xz" | sha256sum -c --quiet -
    xz -df "$3.xz"
    echo "$2" > "$3.digest"
}

stage() {
    local digest
    if [[ ${1-} != --external-rpms ]] && ! compgen -G '/cache/rpms/*/*.rpm' >/dev/null; then
        echo "error: /cache/rpms holds no RPMs: run cargo xtask rpms first" >&2
        exit 1
    fi
    digest=$(pin azurelinux base-image-digest)
    mkdir -p "$images"
    if [[ ! -f $images/base.vhdx || $(<"$images/base.vhdx.digest") != "$digest" ]]; then
        fetch "$(pin azurelinux base-image)" "$digest" "$images/base.vhdx"
    fi
    if [[ ! -f $images/ssh/id_ed25519 ]]; then
        mkdir -p "$images/ssh"
        ssh-keygen -q -t ed25519 -N '' -C hv-root -f "$images/ssh/id_ed25519"
    fi
    # images --rpms' RPMs (/rpms), in a repository of their own: the Image
    # Customizer indexes its RPM source in place, and Docker Desktop's bind
    # mounts can't rewrite the repodata/ that a downloaded rpms/ already holds.
    rm -rf "$images/rpms"
    if [[ ${1-} == --external-rpms ]]; then
        mkdir "$images/rpms"
        cp /rpms/*.rpm "$images/rpms/"
    fi
    rm -rf "$images/config"
    cp -r /src/images/azurelinux "$images/config"
    # Files from a Windows checkout look executable; the image gets normal modes.
    find "$images/config" -type f ! -path '*/scripts/*' -exec chmod 644 {} +
    cp "$images/ssh/id_ed25519.pub" "$images/config/files/authorized_keys"
}

# boot_files <disk> <directory>: copies the kernel, initramfs, config, and
# command line of the disk's only kernel into <directory>.
boot_files() {
    local part start size release
    part=$(sfdisk -J "$1" | jq '.partitiontable.partitions[]
        | select(.type == "4F68BCE3-E8CD-4DB1-96E7-FBCAF984B709")')
    start=$(jq .start <<<"$part")
    size=$(jq .size <<<"$part")
    dd if="$1" of="$images/root.ext4" bs=1M iflag=skip_bytes,count_bytes \
        skip=$((start * 512)) count=$((size * 512)) conv=sparse status=none
    release=$(debugfs -R 'ls -p /usr/lib/modules' "$images/root.ext4" 2>/dev/null \
        | awk -F/ '$6 ~ /^[0-9]/ { print $6 }')
    rm -rf "$2"
    mkdir -p "$2"
    debugfs -f - "$images/root.ext4" >/dev/null 2>&1 <<EOF
dump /boot/vmlinuz-$release $2/vmlinuz
dump /boot/initramfs-$release.img $2/initramfs.img
dump /boot/config-$release $2/config
dump /etc/kernel/cmdline $2/cmdline
EOF
    rm "$images/root.ext4"
    echo "$release" > "$2/release"
    [[ -s $2/vmlinuz && -s $2/initramfs.img ]]
    grep -q "root=PARTUUID=$(jq -r '.uuid | ascii_downcase' <<<"$part") " "$2/cmdline"
}

finish() {
    boot_files "$images/root.raw" /out/root-boot
    grep -qx CONFIG_RUST=y /out/root-boot/config
    cp --sparse=always "$images/root.raw" "$images/child.raw" /out/
    if [[ ${1-} == --no-minimal ]]; then
        # xtask, which has read images --minimal's files already, publishes them as
        # the host's user, who may not be able to delete what this container's root
        # left here.
        rm -rf /out/minimal
    else
        minimal
    fi
    rm -rf /out/ssh
    cp -r "$images/ssh" /out/ssh
}

minimal() {
    bash /src/images/minimal/build.sh "$(pin azurelinux kernel-srpm)" /out/minimal
}

case "$*" in
stage | "stage --external-rpms" | finish | "finish --no-minimal" | minimal) "$@" ;;
*)
    echo "usage: images.sh stage [--external-rpms] | finish [--no-minimal] | minimal" >&2
    exit 2
    ;;
esac
