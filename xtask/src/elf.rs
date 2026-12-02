//! Flat images of ELF executables, like `llvm-objcopy -O binary` makes. A bare-metal package that
//! follows the Linux boot protocol, such as the root test payloads, boots from its flat image as a
//! bzImage (docs/PLAN.md section 4.2).

use anyhow::{Context, Result, ensure};

/// The program-header type of loadable segments.
const PT_LOAD: u32 = 1;
/// The size of an ELF64 program header.
const PHDR_SIZE: u64 = 56;
/// The largest flat image, far larger than any bare-metal package.
const MAX_SIZE: u64 = 256 << 20;

/// The flat image of the ELF64 executable `elf`: the file contents of its loadable segments, each
/// at its physical address less the lowest one, with zeros in between.
pub fn flatten(elf: &[u8]) -> Result<Vec<u8>> {
    ensure!(
        elf.starts_with(b"\x7fELF\x02\x01"),
        "not a little-endian ELF64 file"
    );
    let phoff = u64_at(elf, 0x20)?;
    let phentsize = u64::from(u16_at(elf, 0x36)?);
    let phnum = u64::from(u16_at(elf, 0x38)?);
    ensure!(phentsize >= PHDR_SIZE, "the program headers are too small");
    let mut segments = Vec::new();
    for index in 0..phnum {
        let header = index
            .checked_mul(phentsize)
            .and_then(|offset| offset.checked_add(phoff))
            .context("the program headers lie past 2^64")?;
        let header = bytes(elf, header, phentsize).context("the program headers are truncated")?;
        if u32_at(header, 0)? != PT_LOAD {
            continue;
        }
        let offset = u64_at(header, 8)?;
        let paddr = u64_at(header, 24)?;
        let size = u64_at(header, 32)?;
        if size == 0 {
            continue;
        }
        let data = bytes(elf, offset, size).context("a segment lies past the end of the file")?;
        let end = paddr
            .checked_add(size)
            .context("a segment ends past 2^64")?;
        segments.push((paddr, end, data));
    }
    segments.sort_by_key(|&(paddr, ..)| paddr);
    let start = segments
        .first()
        .context("no loadable segment has contents")?
        .0;
    let end = segments
        .iter()
        .map(|&(_, end, _)| end)
        .max()
        .unwrap_or(start);
    ensure!(
        end - start <= MAX_SIZE,
        "the segments span {:#x} bytes",
        end - start
    );
    let mut image = vec![0; (end - start) as usize];
    let mut filled = start;
    for (paddr, end, data) in segments {
        ensure!(paddr >= filled, "two segments overlap at {paddr:#x}");
        let at = (paddr - start) as usize;
        image[at..at + data.len()].copy_from_slice(data);
        filled = end;
    }
    Ok(image)
}

/// The `len` bytes of `elf` at `offset`, if it has them.
fn bytes(elf: &[u8], offset: u64, len: u64) -> Option<&[u8]> {
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(usize::try_from(len).ok()?)?;
    elf.get(start..end)
}

fn field<const N: usize>(elf: &[u8], offset: u64) -> Result<[u8; N]> {
    let bytes = bytes(elf, offset, N as u64).context("the ELF headers are truncated")?;
    Ok(bytes.try_into().expect("N bytes"))
}

fn u16_at(elf: &[u8], offset: u64) -> Result<u16> {
    field(elf, offset).map(u16::from_le_bytes)
}

fn u32_at(elf: &[u8], offset: u64) -> Result<u32> {
    field(elf, offset).map(u32::from_le_bytes)
}

fn u64_at(elf: &[u8], offset: u64) -> Result<u64> {
    field(elf, offset).map(u64::from_le_bytes)
}

#[cfg(test)]
mod tests;
