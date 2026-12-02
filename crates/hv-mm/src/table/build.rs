// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Building the table at boot from the memory map (§4.2).

use alloc::vec;

use super::*;
use crate::region::{Region, RegionKind};
#[cfg(verus_only)]
use crate::table::spec::{state_of, valid_code, with_range};
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The frames below 4 GiB, where platforms place the chipset's MMIO: the table always has codes
/// for them.
pub const LOW_FRAMES: u64 = 0x10_0000;

impl FrameTable {
    /// Builds the table from the memory map: RAM regions are the root's, hv's regions are hv's,
    /// and every other frame below `limit`, the number of frames that the platform's physical
    /// addresses reach, is reserved.
    pub fn new(regions: &[Region], limit: u64) -> (table: FrameTable)
        requires
            crate::region::spec::valid(regions@, limit as nat),
            LOW_FRAMES <= limit <= usize::MAX,
        ensures
            table.wf(),
            table.spec_frames() == limit,
            table@ == spec::initial(regions@, limit as nat),
            spec::booting(table@),
    {
        let span = match regions.len() {
            0 => LOW_FRAMES,
            n => {
                assert(regions@[n - 1].fits(limit as nat));
                (regions[n - 1].start + regions[n - 1].pages).max(LOW_FRAMES)
            },
        };
        let mut table = FrameTable { codes: vec![RESERVED; span as usize], limit };
        assert(table@ =~= spec::described(regions@, 0, limit as nat));
        let mut i = 0;
        while i < regions.len()
            invariant
                crate::region::spec::valid(regions@, limit as nat),
                i <= regions@.len(),
                table.inv(),
                table.limit == limit,
                table@ == spec::described(regions@, i as int, limit as nat),
                spec::booting(table@),
            decreases regions@.len() - i,
        {
            let region = regions[i];
            assert(regions@[i as int].fits(limit as nat));
            let code = match region.kind {
                RegionKind::Ram => ROOT,
                RegionKind::Hv => HV,
                RegionKind::Reserved => RESERVED,
            };
            table.set_range(region.start, region.start + region.pages, code);
            i += 1;
        }
        table
    }

    /// Marks frames `start..start + pages` reserved: a range that the firmware keeps and the root
    /// may access, such as an RMRR or an ACPI table. hv marks them before it allocates anything.
    /// Fails, changing nothing, if the range leaves the table or holds frames of hv's.
    pub fn reserve(&mut self, start: u64, pages: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> start + pages <= old(self).spec_frames() && forall|f: nat|
                start <= f < start + pages ==> !(#[trigger] old(self)@[f] is Hv),
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    start as nat,
                    (start + pages) as nat,
                    FrameState::Reserved,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        if pages > self.limit || start > self.limit - pages {
            return Err(Error::Invalid);
        }
        let ghost initial = self@;
        let end = (start + pages).min(self.codes.len() as u64);
        if start < end {
            if self.has_code(start, end, HV) {
                return Err(Error::Invalid);
            }
            self.set_range(start, end, RESERVED);
        }
        assert(self@ =~= with_range(
            initial,
            start as nat,
            (start + pages) as nat,
            FrameState::Reserved,
        ));
        Ok(())
    }

    /// Gives hv frames `start..start + pages` of MMIO that it keeps from the root, such as the
    /// IOMMU's registers. Fails, changing nothing, if the range leaves the first 4 GiB and the
    /// memory map or holds RAM.
    pub fn claim(&mut self, start: u64, pages: u64) -> (result: Result<(), Error>)
        requires
            old(self).wf(),
            spec::booting(old(self)@),
        ensures
            final(self).wf(),
            final(self).spec_frames() == old(self).spec_frames(),
            spec::booting(final(self)@),
            result is Ok <==> start + pages <= old(self).spec_span() && forall|f: nat|
                start <= f < start + pages ==> !(#[trigger] old(self)@[f] is Root),
            match result {
                Ok(()) => final(self)@ == with_range(
                    old(self)@,
                    start as nat,
                    (start + pages) as nat,
                    FrameState::Hv,
                ),
                Err(_) => final(self)@ == old(self)@,
            },
    {
        let span = self.codes.len() as u64;
        if pages > span || start > span - pages || self.has_code(start, start + pages, ROOT) {
            return Err(Error::Invalid);
        }
        self.set_range(start, start + pages, HV);
        Ok(())
    }

    /// Whether a frame in `start..end` has code `code`.
    fn has_code(&self, start: u64, end: u64, code: u16) -> (found: bool)
        requires
            self.inv(),
            start <= end <= self.codes@.len(),
        ensures
            found <==> exists|f: nat| start <= f < end && #[trigger] self@[f] == state_of(code),
    {
        let mut frame = start;
        while frame < end
            invariant
                self.inv(),
                start <= frame <= end <= self.codes@.len(),
                forall|f: nat| start <= f < frame ==> self@[f] != state_of(code),
            decreases end - frame,
        {
            if self.codes[frame as usize] == code {
                assert(self@[frame as nat] == state_of(code));
                return true;
            }
            frame += 1;
        }
        false
    }

    /// Gives frames `start..end` the owner that `code` stands for, extending the codes to them.
    fn set_range(&mut self, start: u64, end: u64, code: u16)
        requires
            old(self).inv(),
            start <= end <= old(self).limit,
            valid_code(code),
        ensures
            final(self).inv(),
            final(self).limit == old(self).limit,
            final(self)@ == with_range(old(self)@, start as nat, end as nat, state_of(code)),
    {
        let ghost (initial, limit) = (self@, self.limit);
        while (self.codes.len() as u64) < end
            invariant
                self.inv(),
                end <= self.limit == limit,
                self@ == initial,
            decreases end - self.codes@.len(),
        {
            self.codes.push(RESERVED);
            assert(self@ =~= initial);
        }
        let mut frame = start;
        while frame < end
            invariant
                start <= frame <= end <= self.codes@.len() <= self.limit,
                self.limit == limit,
                self.inv(),
                valid_code(code),
                self@ == with_range(initial, start as nat, frame as nat, state_of(code)),
            decreases end - frame,
        {
            let ghost before = *self;
            self.codes[frame as usize] = code;
            proof {
                super::proofs::lemma_set(before, *self, frame as int, code);
            }
            frame += 1;
            assert(self@ =~= with_range(initial, start as nat, frame as nat, state_of(code)));
        }
    }
}

} // verus!
