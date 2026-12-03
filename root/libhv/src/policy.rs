// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID and MSR policy: what hv can virtualize for a child, and what a child's VPs see.

use std::io;

use hv_abi::hypercall::CallCode;
use hv_abi::policy::{
    CpuidEntry, CpuidQuery, CpuidResult, MSR_POLICY_MAX, MsrPolicyHeader, MsrRange, SET_CPUID_MAX,
    SUPPORTED_CPUID_MAX, SupportedCpuidHeader, VpCpuidHeader,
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
    /// 0Dh names its subleaf.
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
    /// [`HANDLEABLE_MSRS`](hv_abi::policy::HANDLEABLE_MSRS), which a new child's policy holds.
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
}
