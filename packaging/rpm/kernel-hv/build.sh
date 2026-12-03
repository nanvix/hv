#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Builds kernel-hv from the pinned Azure Linux 4 kernel source RPM: the same spec
# and sources, renamed to kernel-hv, with the patches in patches/ applied, with
# kernel-hv.config merged into the kernel config, without the out-of-tree kmod
# subpackages, and with the Rust artifacts that out-of-tree Rust modules need
# added to kernel-hv-devel.
#
# Usage: build.sh <srpm-nevr> <rpm-output-dir>    (runs in the build container)
set -euo pipefail

nevr=$1
out=$2
here=$(dirname "$(readlink -f "$0")")
top=/cache/rpmbuild/kernel-hv
jobs=${HV_JOBS:-8}
# kernel-hv's own release, which follows the source RPM's in the build ID .hv<n>.
# Bump it whenever a change here changes the built kernel, such as a patch or the
# config overlay, so that the new packages upgrade the old ones.
release=1

srpm=/cache/srpms/$nevr.src.rpm
if [[ ! -f $srpm ]]; then
    dnf5 -y download --source --enablerepo=azurelinux-base-source \
        --destdir /cache/srpms "$nevr"
fi
rpmkeys --import /etc/pki/rpm-gpg/RPM-GPG-KEY-azurelinux-4.0-*
# Without the signature level, --checksig also accepts unsigned packages.
rpmkeys --checksig --define '_pkgverify_level signature' "$srpm"

rm -rf "$top"
mkdir -p "$top/SOURCES" "$top/SPECS"

# The spec's FIPS step runs libkcapi's sha512hmac, which needs the kernel's
# AF_ALG hashes; where the container's kernel lacks them (Docker Desktop),
# OpenSSL computes the same HMAC (libkcapi's hmaccalc key and output format).
if ! sha512hmac /dev/null >/dev/null 2>&1; then
    mkdir -p "$top/bin"
    cat > "$top/bin/sha512hmac" <<'EOF'
#!/bin/bash
set -o pipefail
openssl dgst -sha512 -hmac FIPS-FTW-RHT2009 -r "$1" | sed 's/ \*/  /'
EOF
    chmod +x "$top/bin/sha512hmac"
    export PATH=$top/bin:$PATH
fi

cd "$top/SOURCES"
rpm2cpio "$srpm" | cpio -idm --quiet

# The .hv<n> build ID keeps uname -r and /lib/modules distinct from the stock
# kernel. The -devel edits add the Rust artifacts, and keep the proc-macro
# libraries' .rustc metadata through debuginfo stripping; $RPM_BUILD_ROOT and
# $KernelVer are the spec's.
spec=$top/SPECS/kernel-hv.spec
# shellcheck disable=SC2016
sed -e 's/^%global package_name kernel$/%global package_name kernel-hv/' \
    -e "s/^# define buildid \\.local\$/%define buildid .hv$release/" \
    -e 's/^%global _find_debuginfo_opts -r -q$/& --keep-section .rustc/' \
    -e '/^    cp -a include \$RPM_BUILD_ROOT\/lib\/modules\/\$KernelVer\/build\/include$/a\
    cp -a --parents rust/*.rmeta rust/*.so $(find rust -name "*generated*.rs") $RPM_BUILD_ROOT/lib/modules/$KernelVer/build/' \
    kernel.spec > "$spec"
rm kernel.spec
grep -q '^%global package_name kernel-hv$' "$spec"
grep -q "^%define buildid \\.hv$release\$" "$spec"
grep -q '^%global _find_debuginfo_opts -r -q --keep-section \.rustc$' "$spec"
grep -q '^    cp -a --parents rust/\*\.rmeta' "$spec"

# The patches go in through the spec's hook for local patches: its %prep
# git-applies linux-kernel-test.patch, which the source RPM leaves empty.
grep -q '^ApplyOptionalPatch linux-kernel-test\.patch$' "$spec"
if [[ -s linux-kernel-test.patch ]]; then
    echo "build.sh: the source RPM's linux-kernel-test.patch isn't empty: merge it with patches/" >&2
    exit 1
fi
shopt -s nullglob
patches=("$here"/patches/*.patch)
shopt -u nullglob
if ((${#patches[@]})); then
    cat "${patches[@]}" > linux-kernel-test.patch
fi

for f in kernel-*.config; do
    mv "$f" "kernel-hv-${f#kernel-}"
done

for f in *.inc; do
    : > "$f"
done

config=$(echo ./*-x86_64-azl.config)
python3 merge.py "$here/kernel-hv.config" "$config" > config.tmp
mv config.tmp "$config"

rpmbuild -bb --define "_topdir $top" \
    --define "_smp_build_ncpus $jobs" --define "_smp_build_nthreads $jobs" \
    --with baseonly --without efiuki "$spec"

mkdir -p "$out"
find "$top/RPMS" -name 'kernel-hv*.rpm' ! -name '*debuginfo*' -exec cp -t "$out" {} +
