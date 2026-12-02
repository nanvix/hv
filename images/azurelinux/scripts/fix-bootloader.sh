#!/bin/sh
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Fixes up Image Customizer 1.7.0's bootloader reset of Azure Linux 4 images,
# which sets root= to the build-time loop device (for example root=/dev/loop2p2)
# or to the filesystem UUID, keeps the boot entries of removed kernels, and
# leaves runs of spaces in the command line. Afterwards, every kernel command
# line names the root filesystem by partition UUID, as /etc/fstab does. Each
# argument names a serial console (for example ttyS0) whose console= and
# earlyprintk= defaults are dropped.
#
# Runs in the image, as a postCustomization script.
set -eu

root=$(sed -nE 's#^(PARTUUID=[^[:space:]]+)[[:space:]]+/[[:space:]].*#\1#p' /etc/fstab)
if [ -z "$root" ]; then
    echo "no PARTUUID root entry in /etc/fstab" >&2
    exit 1
fi

for entry in /boot/loader/entries/*.conf; do
    [ -e "$(sed -n 's/^linux //p' "$entry")" ] || rm "$entry"
done

fix="s#root=[^[:space:]\"]+#root=$root#"
for tty in "$@"; do
    fix="$fix;s# *(console|earlyprintk)=$tty(,[^[:space:]\"]*)?\\b##g"
done
fix="$fix;s#([^ ])  +#\\1 #g"
sed -i -E "$fix" /etc/kernel/cmdline
sed -i -E "/^GRUB_CMDLINE_LINUX/{$fix}" /etc/default/grub
sed -i -E "/kernelopts=/{$fix}" /boot/grub2/grub.cfg
sed -i -E "/^options /{$fix}" /boot/loader/entries/*.conf
for file in /etc/kernel/cmdline /boot/loader/entries/*.conf; do
    grep -q "root=$root " "$file"
done
