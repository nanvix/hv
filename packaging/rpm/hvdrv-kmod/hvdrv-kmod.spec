# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# hvdrv for one kernel-hv release: build.sh defines kver (its uname -r) and krel
# (its version and release, as an RPM release can hold them).
%global debug_package %{nil}
# No %changelog: the package's release follows the kernel's.
%global source_date_epoch_from_changelog 0

Name:           hvdrv-kmod
Version:        0.1.0
Release:        1.k%{krel}
Summary:        hv's root partition driver, /dev/hv, for kernel-hv %{kver}
License:        MIT OR GPL-2.0-only
URL:            https://github.com/nanvix/hv
Source0:        hvdrv.tar.gz
Source1:        hvdrv.conf
Source2:        90-hvdrv.rules
ExclusiveArch:  x86_64
BuildRequires:  kernel-hv-devel-uname-r = %{kver}
BuildRequires:  systemd-rpm-macros
Requires:       kernel-hv-uname-r = %{kver}
Requires(post): kmod
Requires(postun): kmod

%description
hvdrv, hv's driver in the root partition's kernel. It loads at boot, finds hv
through hv's CPUID discovery leaves, and creates /dev/hv for the root's VMMs; on
a machine without hv, it says so and creates no /dev/hv.

%prep
%setup -q -c

%build
# The module must use the kernel's rustc, whatever rustup's default.
export RUSTUP_TOOLCHAIN=system
rustfmt --check --edition 2021 --style-edition 2024 $(find root/hvdrv -name '*.rs')
make -C /usr/src/kernels/%{kver} M="$PWD/root/hvdrv" MO="$PWD/build" %{?_smp_mflags} \
    KRUSTFLAGS=-Dwarnings KCFLAGS=-Werror CLIPPY=1 modules

%check
export RUSTUP_TOOLCHAIN=system
rustc --edition 2021 --test -Dwarnings root/hvdrv/host_tests.rs -o host-tests
./host-tests
# The test build and the user-space test only run on a root (docs/hvdrv.md), but they must build.
HV_JOBS=%{_smp_build_ncpus} bash root/hvdrv/tests/build.sh /usr/src/kernels/%{kver} test

%install
install -D -m 644 build/hvdrv.ko %{buildroot}/lib/modules/%{kver}/extra/hvdrv.ko
install -D -m 644 %{SOURCE1} %{buildroot}%{_modulesloaddir}/hvdrv.conf
install -D -m 644 %{SOURCE2} %{buildroot}%{_udevrulesdir}/90-hvdrv.rules

%post
depmod -a %{kver}

%postun
depmod -a %{kver}

%files
/lib/modules/%{kver}/extra/hvdrv.ko
%{_modulesloaddir}/hvdrv.conf
%{_udevrulesdir}/90-hvdrv.rules
