// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID, MSR, and hypercall policies: what hv can virtualize for a child, what a child's VPs
//! see, and what hv handles for a child rather than its VMM.

use std::io;

use hv_abi::hypercall::CallCode;
use hv_abi::policy::{
    CpuidEntry, CpuidQuery, CpuidResult, HYPERCALL_POLICY_MAX, HypercallPolicyHeader,
    MSR_POLICY_MAX, MsrPolicyHeader, MsrRange, SET_CPUID_MAX, SUPPORTED_CPUID_MAX,
    SupportedCpuidHeader, TlfsCallCode, VpCpuidHeader,
};

use crate::hvcall::{Plain, bytes, bytes_mut, hvcall};
use crate::{Error, Hv, Partition, Result, Vp};

impl Hv {
    /// What hv can virtualize for a child at each query's leaf and subleaf: the CPU's features
    /// that hv offers a child, leaf 0Dh's XSAVE layout, and leaf 8000_0008h's address widths
    /// (docs/abi.md, "Policy"). It isn't the CPU's CPUID: every other field is zero, for the VMM
    /// to set, such as the vendor, the highest leaves, the signature, the topology, and the caches.
    pub fn supported_cpuid(&self, queries: &[CpuidQuery]) -> Result<Vec<CpuidResult>> {
        const MAX: usize = SUPPORTED_CPUID_MAX as usize;
        #[repr(C)]
        struct Input {
            header: SupportedCpuidHeader,
            queries: [CpuidQuery; MAX],
        }
        // SAFETY: A header and queries of integers, which hv-abi lays out without padding.
        unsafe impl Plain for Input {}

        let mut results = Vec::with_capacity(queries.len());
        for chunk in queries.chunks(MAX) {
            let header = SupportedCpuidHeader {
                count: chunk.len() as u32,
                reserved: 0,
            };
            let empty = CpuidQuery {
                leaf: 0,
                subleaf: 0,
            };
            let mut input = Input {
                header,
                queries: [empty; MAX],
            };
            input.queries[..chunk.len()].copy_from_slice(chunk);
            let input = &bytes(&input)[..size_of::<SupportedCpuidHeader>() + size_of_val(chunk)];
            let mut output = [CpuidResult::default(); MAX];
            let output_bytes =
                &mut bytes_mut(&mut output)[..chunk.len() * size_of::<CpuidResult>()];
            let (name, code) = ("GET_SUPPORTED_CPUID", CallCode::GET_SUPPORTED_CPUID);
            // SAFETY: The query changes no VP's state.
            unsafe { hvcall(&*self.device, name, code, input, output_bytes) }?;
            results.extend_from_slice(&output[..chunk.len()]);
        }
        Ok(results)
    }
}

impl Vp {
    /// Merges `entries` into the VP's CPUID table during setup: each replaces the table's entry
    /// with its leaf, subleaf, and flags. hv takes up to [`SET_CPUID_MAX`] entries a call, all or
    /// none. Outside the hypervisor range, an entry may set only the features that
    /// [`Hv::supported_cpuid`] reports, as hv-abi's
    /// [`feature_bits`](hv_abi::policy::feature_bits) and
    /// [`XSAVE_COMPONENTS`](hv_abi::policy::XSAVE_COMPONENTS) name them, and an entry for leaf 7 or
    /// 0Dh names its subleaf. The table, with the entries merged into it, may report protection
    /// keys only with XSAVE's PKRU component. hv checks the table that each call leaves, whatever
    /// the order of the entries within it, so when `entries` take several calls, leaf 0Dh's
    /// subleaf 0 goes in the call of a leaf 7 entry that reports PKU, or in an earlier one.
    pub fn set_cpuid(&self, entries: &[CpuidEntry]) -> Result<()> {
        const MAX: usize = SET_CPUID_MAX as usize;
        #[repr(C)]
        struct Input {
            header: VpCpuidHeader,
            entries: [CpuidEntry; MAX],
        }
        // SAFETY: A header and entries of integers, which hv-abi lays out without padding.
        unsafe impl Plain for Input {}

        for chunk in entries.chunks(MAX) {
            let header = VpCpuidHeader {
                partition: self.partition,
                vp: self.index,
                count: chunk.len() as u32,
            };
            let empty = CpuidEntry {
                leaf: 0,
                subleaf: 0,
                flags: 0,
                result: CpuidResult::default(),
                reserved: 0,
            };
            let mut input = Input {
                header,
                entries: [empty; MAX],
            };
            input.entries[..chunk.len()].copy_from_slice(chunk);
            let input = &bytes(&input)[..size_of::<VpCpuidHeader>() + size_of_val(chunk)];
            let (name, code) = ("SET_VP_CPUID", CallCode::SET_VP_CPUID);
            // SAFETY: A CPUID table isn't in the run page.
            unsafe { hvcall(&*self.device, name, code, input, &mut []) }?;
        }
        Ok(())
    }
}

impl Partition {
    /// Replaces the partition's MSR policy during setup: hv handles the MSRs in `ranges`, up to
    /// [`MSR_POLICY_MAX`] of them, and forwards the others to the VMM. The ranges may hold only
    /// [`HANDLEABLE_MSRS`](hv_abi::policy::HANDLEABLE_MSRS), a fast path's synthetic MSRs all or
    /// none. A new child's policy holds those outside the hypervisor range
    /// ([`HYPERVISOR_MSRS`](hv_abi::policy::HYPERVISOR_MSRS)).
    pub fn set_msr_policy(&self, ranges: &[MsrRange]) -> Result<()> {
        const NAME: &str = "SET_MSR_POLICY";
        const MAX: usize = MSR_POLICY_MAX as usize;
        #[repr(C)]
        struct Input {
            header: MsrPolicyHeader,
            ranges: [MsrRange; MAX],
        }
        // SAFETY: A header and ranges of integers, which hv-abi lays out without padding.
        unsafe impl Plain for Input {}

        if ranges.len() > MAX {
            return Err(Error::io(NAME, io::ErrorKind::InvalidInput.into()));
        }
        let header = MsrPolicyHeader {
            partition: self.id,
            count: ranges.len() as u32,
            reserved: 0,
        };
        let empty = MsrRange { first: 0, last: 0 };
        let mut input = Input {
            header,
            ranges: [empty; MAX],
        };
        input.ranges[..ranges.len()].copy_from_slice(ranges);
        let input = &bytes(&input)[..size_of::<MsrPolicyHeader>() + size_of_val(ranges)];
        let code = CallCode::SET_MSR_POLICY;
        // SAFETY: The MSR policy isn't in a run page.
        unsafe { hvcall(&*self.device, NAME, code, input, &mut []) }
    }

    /// Replaces the partition's hypercall policy during setup: hv handles the child's TLFS
    /// hypercalls in `codes`, up to [`HYPERCALL_POLICY_MAX`] of them, and forwards the others to
    /// the VMM (docs/abi.md, "Enlightenment fast paths"). The codes must make up whole fast paths
    /// that hv has ([`FAST_PATHS`](hv_abi::policy::FAST_PATHS)), and a partition with any of them
    /// finalizes only with the hypercall page's MSRs in its MSR policy. An hv without fast paths
    /// doesn't know the call.
    pub fn set_hypercall_policy(&self, codes: &[TlfsCallCode]) -> Result<()> {
        const NAME: &str = "SET_HYPERCALL_POLICY";
        const MAX: usize = HYPERCALL_POLICY_MAX as usize;
        #[repr(C)]
        struct Input {
            header: HypercallPolicyHeader,
            codes: [TlfsCallCode; MAX],
        }
        // SAFETY: A header and codes of integers, which hv-abi lays out without padding.
        unsafe impl Plain for Input {}

        if codes.len() > MAX {
            return Err(Error::io(NAME, io::ErrorKind::InvalidInput.into()));
        }
        let header = HypercallPolicyHeader {
            partition: self.id,
            count: codes.len() as u32,
            reserved: 0,
        };
        let mut input = Input {
            header,
            codes: [TlfsCallCode(0); MAX],
        };
        input.codes[..codes.len()].copy_from_slice(codes);
        let input = &bytes(&input)[..size_of::<HypercallPolicyHeader>() + size_of_val(codes)];
        let code = CallCode::SET_HYPERCALL_POLICY;
        // SAFETY: The hypercall policy isn't in a run page.
        unsafe { hvcall(&*self.device, NAME, code, input, &mut []) }
    }
}
