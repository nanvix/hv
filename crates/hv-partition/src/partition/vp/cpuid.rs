// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VPs' CPUID tables (§4.8): what hv can virtualize for each CPUID leaf, from which the
//! VMM builds its VPs' tables, and the tables, which a VP's CPUID exits read. A VP's table is
//! its own, keyed by leaf and, where the entry says that it's significant, subleaf, and its VMM
//! fills it while the child is in setup.

use super::*;

#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// GetSupportedCpuid: what hv can virtualize for each CPUID leaf and subleaf of `queries`,
    /// into `results`, in order: EAX, EBX, ECX, and EDX. The VMM builds its VPs' CPUID tables from
    /// them.
    pub fn get_supported_cpuid(&self, queries: &[(u32, u32)], results: &mut [[u32; 4]])
        requires
            queries@.len() <= old(results)@.len(),
        ensures
            final(results)@.len() == old(results)@.len(),
            forall|k: int|
                #![trigger final(results)@[k]]
                0 <= k < queries@.len() ==> V::supported(
                    (queries@[k].0 as nat, queries@[k].1 as nat),
                ) == (
                    final(results)@[k][0] as nat,
                    final(results)@[k][1] as nat,
                    final(results)@[k][2] as nat,
                    final(results)@[k][3] as nat,
                ),
    {
        let mut k: usize = 0;
        while k < queries.len()
            invariant
                k <= queries@.len() <= results@.len(),
                results@.len() == old(results)@.len(),
                forall|j: int|
                    #![trigger results@[j]]
                    0 <= j < k ==> V::supported((queries@[j].0 as nat, queries@[j].1 as nat)) == (
                        results@[j][0] as nat,
                        results@[j][1] as nat,
                        results@[j][2] as nat,
                        results@[j][3] as nat,
                    ),
            decreases queries@.len() - k,
        {
            let (leaf, subleaf) = queries[k];
            results[k] = self.vps.supported_cpuid(leaf, subleaf);
            k += 1;
        }
    }
}

} // verus!
