# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# hv's root tools, which build.sh builds with Cargo before rpmbuild packages them.
%global debug_package %{nil}
# No %changelog: the package follows hv's tree.
%global source_date_epoch_from_changelog 0

Name:           hv-tools
Version:        0.1.0
Release:        1
Summary:        hvctl and hv-testvmm, which run hv's child partitions
License:        MIT
URL:            https://github.com/nanvix/hv
Source0:        hvctl
Source1:        hv-testvmm
Source2:        hv-partition@.service
Source3:        child-payload.bin
Source4:        partition.toml
Source5:        driver.sh
Source6:        hv-test-child-payload.service
Source7:        hv-tools.conf
Source8:        hv-bm
Source9:        hv-bm-probe
Source10:       hv-bm.service
Source11:       root-checks.sh
Source12:       hang.sh
Source13:       child-tests.tar
Source14:       child-test.sh
ExclusiveArch:  x86_64
BuildRequires:  systemd-rpm-macros
Requires:       systemd

%description
hvctl manages hv's child partitions: it installs their manifests in
/etc/hv/partitions, and hv-partition@<name>.service supervises each one's VMM,
OpenVMM or hv-testvmm, which runs flat test payloads. The VMMs need /dev/hv,
which hvdrv-kmod creates under hv. A tmpfiles.d file lets the VMMs' memfds
have 2 MiB pages (transparent_hugepage/shmem_enabled = advise).

%package tests
Summary:        hv's child-payload scenario, and the bare-metal stick's runner and tests
Requires:       %{name} = %{version}-%{release}

%description tests
The child-payload scenario's flat payload, partition manifest, and driver.
hv-test-child-payload.service runs the driver once the system is up, when the
kernel's command line has hv.test=child-payload, and the driver reports the
outcome through QEMU's isa-debug-exit device.

The bare-metal stick's runner, hv-bm, which hv-bm.service starts when the
kernel's command line has hv.bm.stage, and its tests in /usr/libexec/hv/bm:
the probe, which records the machine without hv; root-checks, which checks the
OS that runs it, the root under hv or Linux alone; hang, which stops it dead for
the platform's watchdog, to rehearse the watchdog's evidence; and the child
tests, lifecycle-churn, child-triple-fault, map-stress, isolation-probes and
root-reboot-children, which run their scenarios' drivers, manifests and
payloads from /usr/lib/hv/tests/esp.

%install
install -D -m 755 %{SOURCE0} %{buildroot}%{_bindir}/hvctl
install -D -m 755 %{SOURCE1} %{buildroot}%{_bindir}/hv-testvmm
install -D -m 644 %{SOURCE2} %{buildroot}%{_unitdir}/hv-partition@.service
install -d -m 755 %{buildroot}%{_sysconfdir}/hv/partitions
install -D -m 644 %{SOURCE3} %{buildroot}%{_prefix}/lib/hv/tests/child-payload.bin
install -D -m 644 %{SOURCE4} %{buildroot}%{_prefix}/lib/hv/tests/child-payload.toml
install -D -m 755 %{SOURCE5} %{buildroot}%{_libexecdir}/hv/tests/child-payload
install -D -m 644 %{SOURCE6} %{buildroot}%{_unitdir}/hv-test-child-payload.service
install -D -m 644 %{SOURCE7} %{buildroot}%{_tmpfilesdir}/hv-tools.conf
install -D -m 755 %{SOURCE8} %{buildroot}%{_libexecdir}/hv/hv-bm
install -D -m 755 %{SOURCE9} %{buildroot}%{_libexecdir}/hv/bm/probe
install -D -m 755 %{SOURCE11} %{buildroot}%{_libexecdir}/hv/bm/root-checks
install -D -m 755 %{SOURCE12} %{buildroot}%{_libexecdir}/hv/bm/hang
install -D -m 644 %{SOURCE10} %{buildroot}%{_unitdir}/hv-bm.service
tar -C %{buildroot}%{_prefix}/lib/hv/tests -xf %{SOURCE13}
for driver in %{buildroot}%{_prefix}/lib/hv/tests/esp/hv-test/*.sh; do
    install -D -m 755 %{SOURCE14} %{buildroot}%{_libexecdir}/hv/bm/$(basename "$driver" .sh)
done

%post
%tmpfiles_create hv-tools.conf

%files
%{_bindir}/hvctl
%{_bindir}/hv-testvmm
%{_unitdir}/hv-partition@.service
%{_tmpfilesdir}/hv-tools.conf
%dir %{_sysconfdir}/hv
%dir %{_sysconfdir}/hv/partitions

%files tests
%{_prefix}/lib/hv
%{_libexecdir}/hv
%{_unitdir}/hv-test-child-payload.service
%{_unitdir}/hv-bm.service
