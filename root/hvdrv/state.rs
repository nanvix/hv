// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP state (docs/hvdrv.md, "The /dev/hv interface"): `GET_VP_STATE` and `SET_VP_STATE` copy a VP's
//! state, such as its XSAVE state, between the caller's buffer and pages that hvdrv lends hv.

use kernel::{
    page::{PAGE_SIZE, Page},
    prelude::*,
    uaccess::UserSlice,
};

use crate::{
    hv_abi::{
        hypercall::{CallCode, Status},
        vp::{StateType, VP_STATE_MAX_PAGES, VpIndex, VpStateHeader, VpStateOutput},
    },
    hypercall::{self, Pages},
    partition::Partition,
};

/// The largest buffer: the pages that one call takes.
pub(crate) const STATE_MAX: usize = VP_STATE_MAX_PAGES as usize * PAGE_SIZE;

impl Partition {
    /// `GET_VP_STATE`, or `SET_VP_STATE` with `set`: copies VP `index`'s `state` to the caller's
    /// `size` bytes at `buffer`, or from them. Returns the status of the call, and for a get the
    /// state's size, which hv reports even if the buffer is too small. A get into fewer bytes than
    /// the state, or a set from fewer, fails with `INSUFFICIENT_BUFFER`, even when hv would get
    /// enough pages for it.
    pub(crate) fn vp_state(
        &self,
        index: VpIndex,
        state: StateType,
        buffer: UserPtr,
        size: usize,
        set: bool,
    ) -> Result<(Status, u64)> {
        let vp = self.vp(index).ok_or(ENOENT)?;
        // hv reads and writes the state of an idle VP only, which the claim keeps idle.
        let _claim = vp.claim()?;
        let call = Pages::new()?;
        let header = |count: usize| VpStateHeader {
            partition: self.id,
            vp: index,
            state,
            count: count as u32,
            reserved: 0,
        };
        if set {
            // hv takes whole pages, and would read zeros past a buffer that ends inside the
            // state's last page: a set first asks for the state's size, with no pages, under the
            // same claim.
            call.write(0, &header(0))?;
            let status = call.simple(CallCode::GET_VP_STATE).status();
            let output: VpStateOutput = call.read(0)?;
            if status != Status::SUCCESS && status != Status::INSUFFICIENT_BUFFER {
                return Ok((status, 0));
            }
            if output.size > size as u64 {
                return Ok((Status::INSUFFICIENT_BUFFER, 0));
            }
        }
        let count = size.div_ceil(PAGE_SIZE);
        let mut pages = KVec::with_capacity(count, GFP_KERNEL)?;
        for _ in 0..count {
            pages.push(Page::alloc_page(GFP_KERNEL | __GFP_ZERO)?, GFP_KERNEL)?;
        }
        if set {
            let mut reader = UserSlice::new(buffer, size).reader();
            for (page, start) in pages.iter().zip((0..).step_by(PAGE_SIZE)) {
                // SAFETY: Nothing else uses the page.
                unsafe {
                    page.copy_from_user_slice_raw(&mut reader, 0, (size - start).min(PAGE_SIZE))?
                };
            }
        }
        call.write(0, &header(count))?;
        for (page, offset) in pages.iter().zip((size_of::<VpStateHeader>()..).step_by(8)) {
            call.write(offset, &hypercall::frame(page))?;
        }
        if set {
            return Ok((call.simple(CallCode::SET_VP_STATE).status(), 0));
        }
        let mut status = call.simple(CallCode::GET_VP_STATE).status();
        let output: VpStateOutput = call.read(0)?;
        // hv checks the buffer in whole pages, and the caller's may end inside the state's last.
        if status == Status::SUCCESS && output.size > size as u64 {
            status = Status::INSUFFICIENT_BUFFER;
        }
        if status == Status::SUCCESS {
            let mut writer = UserSlice::new(buffer, size).writer();
            let mut bytes = KVec::from_elem(0u8, PAGE_SIZE, GFP_KERNEL)?;
            let state = usize::try_from(output.size).unwrap_or(usize::MAX).min(size);
            for (page, start) in pages.iter().zip((0..state).step_by(PAGE_SIZE)) {
                let len = (state - start).min(PAGE_SIZE);
                // SAFETY: `bytes` has room for `len` bytes, and nothing else uses the page.
                unsafe { page.read_raw(bytes.as_mut_ptr(), 0, len)? };
                writer.write_slice(&bytes[..len])?;
            }
        }
        Ok((status, output.size))
    }
}
