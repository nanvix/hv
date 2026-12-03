# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# OpenVMM with hv's backend, and the UEFI firmware of OpenVMM's UEFI children, which build.sh builds
# and fetches before rpmbuild packages them.
%global debug_package %{nil}
# No %changelog: the package follows hv's pin of the OpenVMM fork.
%global source_date_epoch_from_changelog 0

Name:           openvmm-hv
# OpenVMM's canonical version. The release is [openvmm] rpm-release, which every pin bump
# increases, then the pinned commit of hv's fork, for provenance.
Version:        %{openvmm_version}
Release:        %{openvmm_release}.git%{openvmm_commit}
Summary:        OpenVMM with hv's virt_hv backend, and mu_msvm's UEFI firmware
# OpenVMM is MIT-licensed; mu_msvm's firmware, BSD-2-Clause-Patent.
License:        MIT AND BSD-2-Clause-Patent
URL:            https://github.com/nanvix/openvmm
Source0:        openvmm
Source1:        MSVM.fd
Source2:        openvmm-LICENSE
Source3:        mu_msvm-LICENSE
ExclusiveArch:  x86_64

%description
OpenVMM, built from hv's fork of it (nanvix/openvmm), with the virt_hv backend,
which runs hv's child partitions through /dev/hv: hvctl starts /usr/bin/openvmm for
each partition whose manifest names it. The package also carries mu_msvm's UEFI
firmware, version %{mu_msvm_version}, as /usr/share/openvmm/MSVM.fd, which UEFI
children such as Azure Linux boot.

%prep
cp %{SOURCE2} %{SOURCE3} .

%install
install -D -m 755 %{SOURCE0} %{buildroot}%{_bindir}/openvmm
install -D -m 644 %{SOURCE1} %{buildroot}%{_datadir}/openvmm/MSVM.fd

%files
%license openvmm-LICENSE mu_msvm-LICENSE
%{_bindir}/openvmm
%dir %{_datadir}/openvmm
%{_datadir}/openvmm/MSVM.fd
