//! hv's ELF image: validation and loading.
//!
//! hv is a static ELF64 x86-64 executable (`ET_EXEC`), linked in the higher half. Its `PT_LOAD`
//! segments start on page boundaries and don't overlap, and its entry point lies in an executable
//! segment's bytes from the file. hvloader copies the segments into one physically contiguous
//! range, at the same offsets from each other as in the virtual address space, and maps each
//! segment at its virtual address.

use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use hv_abi::boot::PAGE_SIZE;

/// The lowest higher-half address with 4-level paging.
const HIGHER_HALF: u64 = 0xffff_8000_0000_0000;

/// The ELF magic, then `ELFCLASS64`, `ELFDATA2LSB`, and `EV_CURRENT`.
const IDENT: &[u8] = b"\x7fELF\x02\x01\x01";
const EV_CURRENT: u32 = 1;
const HEADER_SIZE: usize = 64;
const PROGRAM_HEADER_SIZE: usize = 56;
const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PF_X: u32 = 1;
const PF_W: u32 = 2;

/// Why an ELF image was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error(pub &'static str);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// A validated image.
#[derive(Debug)]
pub struct Image<'a> {
    file: &'a [u8],
    entry: u64,
    virt: Range<u64>,
    segments: Vec<Segment>,
}

/// A loadable segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The pages that the segment occupies.
    pub virt: Range<u64>,
    pub writable: bool,
    executable: bool,
    file: Range<usize>,
}

impl<'a> Image<'a> {
    pub fn parse(file: &'a [u8]) -> Result<Self, Error> {
        let header = file
            .get(..HEADER_SIZE)
            .filter(|header| header.starts_with(IDENT) && u16_at(header, 18) == EM_X86_64)
            .filter(|header| u32_at(header, 20) == EV_CURRENT)
            .filter(|header| usize::from(u16_at(header, 52)) == HEADER_SIZE)
            .filter(|header| usize::from(u16_at(header, 54)) == PROGRAM_HEADER_SIZE)
            .ok_or(Error("not a little-endian ELF64 image for x86-64"))?;
        if u16_at(header, 16) != ET_EXEC {
            return Err(Error("not a static executable (ET_EXEC)"));
        }
        let headers = usize::from(u16_at(header, 56)) * PROGRAM_HEADER_SIZE;
        let table = usize::try_from(u64_at(header, 32))
            .ok()
            .and_then(|start| file.get(start..start.checked_add(headers)?))
            .ok_or(Error("the program headers lie outside the file"))?;
        let mut segments = Vec::new();
        for program_header in table.as_chunks::<PROGRAM_HEADER_SIZE>().0 {
            match u32_at(program_header, 0) {
                PT_LOAD => {
                    if let Some(segment) = Segment::parse(program_header, file.len())? {
                        segments.push(segment);
                    }
                }
                PT_DYNAMIC | PT_INTERP => return Err(Error("the image needs a dynamic loader")),
                _ => {}
            }
        }
        segments.sort_by_key(|segment| segment.virt.start);
        if segments
            .windows(2)
            .any(|pair| pair[0].virt.end > pair[1].virt.start)
        {
            return Err(Error("two segments overlap"));
        }
        let (Some(first), Some(last)) = (segments.first(), segments.last()) else {
            return Err(Error("no loadable segment"));
        };
        if first.virt.start < HIGHER_HALF {
            return Err(Error("a segment lies outside the higher half"));
        }
        let entry = u64_at(header, 24);
        let virt = first.virt.start..last.virt.end;
        // The entry point must be in an executable segment's bytes from the file, not in the zeros
        // that pad the segment to its memory size and its last page.
        let in_code = |segment: &Segment| {
            let code = segment.virt.start..segment.virt.start + segment.file.len() as u64;
            segment.executable && code.contains(&entry)
        };
        if !segments.iter().any(in_code) {
            return Err(Error(
                "the entry point lies outside the executable segments",
            ));
        }
        Ok(Self {
            file,
            entry,
            virt,
            segments,
        })
    }

    pub fn entry(&self) -> u64 {
        self.entry
    }

    /// The pages from the first segment's start to the last segment's end.
    pub fn virt(&self) -> Range<u64> {
        self.virt.clone()
    }

    /// The size of [`Self::virt`], in bytes.
    pub fn size(&self) -> u64 {
        self.virt.end - self.virt.start
    }

    /// The segments, in address order.
    pub fn segments(&self) -> &[Segment] {
        &self.segments
    }

    /// Copies the segments into `memory`, which backs [`Self::virt`], and zeroes the rest.
    ///
    /// # Panics
    ///
    /// If `memory` isn't [`Self::size`] bytes long: callers allocate it from that size.
    pub fn load(&self, memory: &mut [u8]) {
        assert_eq!(memory.len() as u64, self.size(), "memory backs the image");
        memory.fill(0);
        for segment in &self.segments {
            let start = (segment.virt.start - self.virt.start) as usize;
            let data = &self.file[segment.file.clone()];
            memory[start..start + data.len()].copy_from_slice(data);
        }
    }
}

impl Segment {
    /// Parses a `PT_LOAD` program header; empty segments yield `None`.
    fn parse(header: &[u8], file_size: usize) -> Result<Option<Self>, Error> {
        let flags = u32_at(header, 4);
        let (offset, virt) = (u64_at(header, 8), u64_at(header, 16));
        let (file_bytes, memory_bytes) = (u64_at(header, 32), u64_at(header, 40));
        if file_bytes > memory_bytes {
            return Err(Error("a segment has more bytes in the file than in memory"));
        }
        // An empty segment occupies no pages, so its address doesn't matter.
        if memory_bytes == 0 {
            return Ok(None);
        }
        if !virt.is_multiple_of(PAGE_SIZE) {
            return Err(Error("a segment starts off a page boundary"));
        }
        let file_end = offset
            .checked_add(file_bytes)
            .filter(|&end| end <= file_size as u64)
            .ok_or(Error("a segment's data lies outside the file"))?;
        let end = virt
            .checked_add(memory_bytes)
            .and_then(|end| end.checked_next_multiple_of(PAGE_SIZE))
            .ok_or(Error("a segment overflows the address space"))?;
        Ok(Some(Self {
            virt: virt..end,
            writable: flags & PF_W != 0,
            executable: flags & PF_X != 0,
            file: offset as usize..file_end as usize,
        }))
    }
}

fn u16_at(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes([bytes[offset], bytes[offset + 1]])
}

fn u32_at(bytes: &[u8], offset: usize) -> u32 {
    u32::from(u16_at(bytes, offset)) | u32::from(u16_at(bytes, offset + 2)) << 16
}

fn u64_at(bytes: &[u8], offset: usize) -> u64 {
    u64::from(u32_at(bytes, offset)) | u64::from(u32_at(bytes, offset + 4)) << 32
}

#[cfg(test)]
mod tests;
