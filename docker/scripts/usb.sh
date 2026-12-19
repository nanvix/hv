#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# cargo xtask image usb's test-lab options and the stick's update key (docs/bare-metal.md): edits
# the root partition of the USB image /out/<image> in place, with debugfs, before xtask publishes
# the image.
#   usb.sh <image> [--autologin-tty1] [--ssh-key <file in /out>] [--update-key <file in /out>]
set -euo pipefail

image=/out/$1
shift
work=/cache/usb
rm -rf "$work"
mkdir -p "$work"

# The image's root partition, which debugfs opens at its offset in the disk.
part=$(sfdisk -J "$image" | jq '.partitiontable.partitions[]
    | select(.type == "4F68BCE3-E8CD-4DB1-96E7-FBCAF984B709")')
if [[ -z $part ]]; then
    echo "error: $image has no root partition" >&2
    exit 1
fi
fs="$image?offset=$(($(jq .start <<<"$part") * 512))"

# edit: runs the debugfs commands on stdin, writably. debugfs's exit status ignores its commands'
# failures, so every change is read back afterwards.
edit() {
    debugfs -w -f - "$fs" >"$work/debugfs.log" 2>&1
}

# check <path> <file>: fails unless the image's <path> holds <file>'s contents.
check() {
    if ! cmp -s <(debugfs -R "cat $1" "$fs" 2>/dev/null) "$2"; then
        echo "error: failed to write $1 in $image:" >&2
        cat "$work/debugfs.log" >&2
        exit 1
    fi
}

# --autologin-tty1: getty@tty1 logs root in, as serial-getty@ttyS1 already does.
autologin() {
    local dir=/etc/systemd/system/getty@tty1.service.d
    cat >"$work/autologin.conf" <<'EOF'
# cargo xtask image usb --autologin-tty1: root logs in on tty1 without a password. Test labs only.
[Service]
ExecStart=
ExecStart=-/sbin/agetty --autologin root --noreset --noclear --issue-file=/etc/issue:/etc/issue.d:/run/issue.d:/usr/lib/issue.d - ${TERM}
EOF
    edit <<EOF
mkdir $dir
cd $dir
write $work/autologin.conf autologin.conf
sif autologin.conf mode 0100644
sif autologin.conf uid 0
sif autologin.conf gid 0
EOF
    check "$dir/autologin.conf" "$work/autologin.conf"
}

# --ssh-key <file>: root's authorized_keys gains the file's keys, after the build's own.
ssh_key() {
    local keys=/root/.ssh/authorized_keys
    debugfs -R "dump $keys $work/authorized_keys" "$fs" 2>/dev/null
    if [[ ! -s $work/authorized_keys ]]; then
        echo "error: $image has no $keys" >&2
        exit 1
    fi
    sed -i -e '$a\' "$work/authorized_keys"
    cat "/out/$1" >>"$work/authorized_keys"
    edit <<EOF
cd /root/.ssh
rm authorized_keys
write $work/authorized_keys authorized_keys
sif authorized_keys mode 0100600
sif authorized_keys uid 0
sif authorized_keys gid 0
EOF
    check "$keys" "$work/authorized_keys"
}

# --update-key <file>: the stick's self-update key, /etc/hv/bm/allowed_signers, for the file's one
# ssh-ed25519 public key, in ssh-keygen -Y verify's format.
update_key() {
    local dir=/etc/hv/bm
    printf 'hv-bm-update namespaces="hv-bm-update" %s\n' "$(cat "/out/$1")" >"$work/allowed_signers"
    edit <<EOF
mkdir /etc/hv
mkdir $dir
cd $dir
write $work/allowed_signers allowed_signers
sif allowed_signers mode 0100644
sif allowed_signers uid 0
sif allowed_signers gid 0
EOF
    check "$dir/allowed_signers" "$work/allowed_signers"
}

while (($#)); do
    case $1 in
    --autologin-tty1) autologin ;;
    --ssh-key)
        ssh_key "$2"
        shift
        ;;
    --update-key)
        update_key "$2"
        shift
        ;;
    *)
        echo "usage: usb.sh <image> [--autologin-tty1] [--ssh-key <file>] [--update-key <file>]" >&2
        exit 2
        ;;
    esac
    shift
done
if ! e2fsck -fn "$fs" >"$work/e2fsck.log" 2>&1; then
    echo "error: the edited root partition of $image fails e2fsck:" >&2
    cat "$work/e2fsck.log" >&2
    exit 1
fi
rm -rf "$work"
