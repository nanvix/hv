// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spike's user-space test (docs/r4l-notes.md). Run it as root with the module loaded
//! (check.sh). It maps the run page and checks that the module sees what it writes; pins each kind
//! of memory that can back child RAM, checks that the module reached exactly the test's pages, and
//! reports which kinds give 2 MiB-contiguous frames; checks that unpinning, and closing the device,
//! release every pin; and makes the VMCALL stub's probe call.

use std::ffi::{c_char, c_int, c_uint, c_ulong, c_void};
use std::fs::{self, File, OpenOptions};
use std::io::Error;
use std::os::fd::{AsRawFd, FromRawFd};
use std::process::ExitCode;
use std::ptr;

use hv_abi::hypercall::{CallResult, Status};

#[allow(dead_code)]
#[path = "../uapi.rs"]
mod uapi;

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const PROT_EXEC: c_int = 4;
const PROT_NONE: c_int = 0;
const MAP_SHARED: c_int = 0x01;
const MAP_PRIVATE: c_int = 0x02;
const MAP_FIXED: c_int = 0x10;
const MAP_ANONYMOUS: c_int = 0x20;
const MAP_HUGETLB: c_int = 0x4_0000;
const HUGE_2MB: c_int = 21 << 26;
const MADV_HUGEPAGE: c_int = 14;
const MADV_NOHUGEPAGE: c_int = 15;
const MFD_CLOEXEC: c_uint = 1;
const MFD_HUGETLB: c_uint = 4;
const MAP_FAILED: *mut c_void = !0 as *mut c_void;
const EINVAL: i32 = 22;
const EBUSY: i32 = 16;
const EFAULT: i32 = 14;
const ENOTTY: i32 = 25;

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        off: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
    fn madvise(addr: *mut c_void, len: usize, advice: c_int) -> c_int;
    fn memfd_create(name: *const c_char, flags: c_uint) -> c_int;
    fn ioctl(fd: c_int, request: c_ulong, ...) -> c_int;
}

type Result<T = ()> = std::result::Result<T, String>;

/// The size of each pinned region: two 2 MiB chunks.
const REGION: usize = 4 << 20;
const LARGE: usize = 2 << 20;

/// The kinds of memory that can back child RAM, and how the test maps them.
const KINDS: [(&str, Backing); 5] = [
    ("anonymous, 4 KiB", Backing::Anonymous(MADV_NOHUGEPAGE)),
    ("anonymous, THP", Backing::Anonymous(MADV_HUGEPAGE)),
    ("memfd, THP", Backing::Memfd(0, MADV_HUGEPAGE)),
    ("hugetlb, 2 MiB", Backing::Hugetlb),
    (
        "memfd, hugetlb 2 MiB",
        Backing::Memfd(MFD_HUGETLB | HUGE_2MB as c_uint, 0),
    ),
];

#[derive(Clone, Copy)]
enum Backing {
    /// Private anonymous memory, with this advice.
    Anonymous(c_int),
    /// A memfd with these flags, shared, with this advice (or none).
    Memfd(c_uint, c_int),
    /// Private anonymous 2 MiB hugetlb pages.
    Hugetlb,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => {
            println!("hv-spike-test: PASS");
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("hv-spike-test: FAIL: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result {
    let device = open()?;
    run_page(&device)?;
    vmcall(&device)?;
    let baseline = pins_held()?;
    println!(
        "{:<22} {:>6} {:>8} {:>6} {:>6}",
        "memory", "pages", "matched", "large", "order"
    );
    for (name, backing) in KINDS {
        let region = Region::new(backing)?;
        pin_round_trip(&device, name, &region)?;
        expect(pins_held()? == baseline, "unpinning released every pin")?;
    }
    misuse(&device)?;
    let region = Region::new(KINDS[0].1)?;
    let other = open()?;
    pin(&other, &region)?;
    drop(other);
    expect(
        pins_held()? == baseline,
        "closing the device released its pins",
    )?;
    Ok(())
}

fn open() -> Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open("/dev/hv-spike")
        .map_err(|error| format!("open /dev/hv-spike: {error}"))
}

/// Maps the run page: the module wrote its magic word, and it reads back what the test writes.
fn run_page(device: &File) -> Result {
    let fd = device.as_raw_fd();
    let size = uapi::RUN_PAGE_SIZE;
    let rw = PROT_READ | PROT_WRITE;
    expect_errno(map(size, rw, MAP_PRIVATE, fd), EINVAL, "a private mapping")?;
    expect_errno(
        map(size / 2, rw, MAP_SHARED, fd),
        EINVAL,
        "a mapping of one page",
    )?;
    expect_errno(
        map(size, rw | PROT_EXEC, MAP_SHARED, fd),
        EINVAL,
        "an executable mapping",
    )?;
    let page = map(size, rw, MAP_SHARED, fd).map_err(|error| format!("mmap: {error}"))?;
    let words = page.cast::<u64>();
    // SAFETY: The mapping is two pages long.
    let (magic, second) = unsafe { (words.read_volatile(), words.add(uapi::PAGE_SIZE / 8)) };
    let value = 0x1234_5678_9abc_def0;
    // SAFETY: As above.
    unsafe { second.write_volatile(value) };
    let mut seen = 0u64;
    request(device, uapi::RUN_PAGE, &mut seen)?;
    // SAFETY: The test mapped `page` above.
    expect(unsafe { munmap(page, size) } == 0, "the run page unmaps")?;
    expect(
        magic == uapi::RUN_PAGE_MAGIC,
        "the run page holds the module's magic word",
    )?;
    expect(
        seen == value,
        "the module reads the test's write to the run page",
    )?;
    println!("run page: magic {magic:#x}, module read {seen:#x}");
    Ok(())
}

/// Makes the probe call through the module's VMCALL stub.
fn vmcall(device: &File) -> Result {
    let mut out = uapi::Vmcall::default();
    request(device, uapi::VMCALL, &mut out)?;
    let signature = out.signature.iter().flat_map(|word| word.to_le_bytes());
    let vendor: String = signature.map(char::from).collect();
    let result = CallResult(out.result);
    println!(
        "vmcall: hypervisor {:?}, called {}, result {:#x}",
        vendor.trim_end_matches('\0'),
        out.called,
        out.result
    );
    expect(out.called == 1, "the stub called the hypervisor")?;
    expect(
        result.status() == Status::INVALID_HYPERCALL_CODE && result.reps_completed() == 0,
        "the probe call failed with INVALID_HYPERCALL_CODE",
    )
}

/// Pins `region`, checks that the module saw the test's pattern and marked every page, and
/// unpins it.
fn pin_round_trip(device: &File, name: &str, region: &Region) -> Result {
    let range = pin(device, region)?;
    let pages = REGION / uapi::PAGE_SIZE;
    println!(
        "{name:<22} {:>6} {:>8} {:>3}/{} {:>6}",
        range.pages,
        range.matched,
        range.large,
        REGION / LARGE,
        range.max_order
    );
    expect(range.pages == pages as u64, "every page was pinned")?;
    expect(
        range.matched == pages as u64,
        "the module read the test's pattern in every page",
    )?;
    for index in 0..pages {
        // SAFETY: The page is in the region.
        let marker = unsafe { region.word(index, 1).read_volatile() };
        expect(
            marker == uapi::MARKER ^ index as u64,
            "the module marked every page",
        )?;
    }
    let unpinned = request(device, uapi::UNPIN, &mut ())?;
    expect(unpinned == pages as c_int, "UNPIN released every page")
}

/// Writes the test's pattern to `region`'s pages, and pins them.
fn pin(device: &File, region: &Region) -> Result<uapi::PinRange> {
    for index in 0..REGION / uapi::PAGE_SIZE {
        // SAFETY: The page is in the region.
        unsafe {
            region
                .word(index, 0)
                .write_volatile(uapi::PATTERN ^ index as u64)
        };
    }
    let mut range = region.range();
    request(device, uapi::PIN, &mut range)?;
    Ok(range)
}

/// Checks that the module refuses misuse.
fn misuse(device: &File) -> Result {
    let region = Region::new(KINDS[0].1)?;
    let mut range = region.range();
    range.addr += 8;
    expect_errno(
        try_request(device, uapi::PIN, &mut range),
        EINVAL,
        "an unaligned PIN",
    )?;
    range.addr = 0;
    expect_errno(
        try_request(device, uapi::PIN, &mut range),
        EFAULT,
        "a PIN of unmapped memory",
    )?;
    pin(device, &region)?;
    expect_errno(
        try_request(device, uapi::PIN, &mut region.range()),
        EBUSY,
        "a second PIN",
    )?;
    request(device, uapi::UNPIN, &mut ())?;
    expect_errno(try_request(device, 0, &mut ()), ENOTTY, "an unknown ioctl")
}

/// A mapping of `REGION` bytes at a 2 MiB-aligned address, inside a reservation of `REGION` plus
/// 2 MiB.
struct Region {
    reservation: *mut c_void,
    base: *mut u8,
}

impl Region {
    fn new(backing: Backing) -> Result<Self> {
        let anonymous = MAP_PRIVATE | MAP_ANONYMOUS;
        let reservation = map(REGION + LARGE, PROT_NONE, anonymous, -1)
            .map_err(|error| format!("reserving address space: {error}"))?;
        let region = Self {
            reservation,
            base: reservation
                .cast::<u8>()
                .map_addr(|addr| addr.next_multiple_of(LARGE)),
        };
        let (flags, fd, advice) = match backing {
            Backing::Anonymous(advice) => (anonymous, None, advice),
            Backing::Hugetlb => (anonymous | MAP_HUGETLB | HUGE_2MB, None, 0),
            Backing::Memfd(memfd_flags, advice) => (MAP_SHARED, Some(memfd(memfd_flags)?), advice),
        };
        let raw_fd = fd.as_ref().map_or(-1, AsRawFd::as_raw_fd);
        // SAFETY: The range is inside the reservation, which the region owns.
        let mapped = unsafe {
            mmap(
                region.base.cast(),
                REGION,
                PROT_READ | PROT_WRITE,
                flags | MAP_FIXED,
                raw_fd,
                0,
            )
        };
        if mapped == MAP_FAILED {
            return Err(format!("mapping the region: {}", Error::last_os_error()));
        }
        // SAFETY: The region is mapped.
        if advice != 0 && unsafe { madvise(mapped, REGION, advice) } != 0 {
            return Err(format!("madvise: {}", Error::last_os_error()));
        }
        Ok(region)
    }

    /// The `PIN` argument for the region.
    fn range(&self) -> uapi::PinRange {
        uapi::PinRange {
            addr: self.base as u64,
            len: REGION as u64,
            ..Default::default()
        }
    }

    /// Returns the address of word `word` of page `index`.
    ///
    /// # Safety
    ///
    /// The page and the word must be within the region.
    unsafe fn word(&self, index: usize, word: usize) -> *mut u64 {
        // SAFETY: The caller guarantees that the word is in the region.
        unsafe {
            self.base
                .add(index * uapi::PAGE_SIZE)
                .cast::<u64>()
                .add(word)
        }
    }
}

impl Drop for Region {
    fn drop(&mut self) {
        // SAFETY: The region owns the reservation, which holds its mapping.
        if unsafe { munmap(self.reservation, REGION + LARGE) } != 0 {
            println!("hv-spike-test: munmap: {}", Error::last_os_error());
        }
    }
}

/// Creates a memfd of `REGION` bytes.
fn memfd(flags: c_uint) -> Result<File> {
    // SAFETY: The name is a NUL-terminated string.
    let fd = unsafe { memfd_create(c"hv-spike".as_ptr(), MFD_CLOEXEC | flags) };
    if fd < 0 {
        return Err(format!("memfd_create: {}", Error::last_os_error()));
    }
    // SAFETY: `memfd_create` returned a new file descriptor, which nothing else owns.
    let file = unsafe { File::from_raw_fd(fd) };
    file.set_len(REGION as u64)
        .map_err(|error| format!("sizing the memfd: {error}"))?;
    Ok(file)
}

fn map(len: usize, prot: c_int, flags: c_int, fd: c_int) -> std::result::Result<*mut c_void, i32> {
    // SAFETY: Without MAP_FIXED, a new mapping doesn't replace any.
    let addr = unsafe { mmap(ptr::null_mut(), len, prot, flags, fd, 0) };
    if addr == MAP_FAILED {
        Err(errno())
    } else {
        Ok(addr)
    }
}

/// Issues ioctl `request` with a pointer to `arg`, and returns its value.
fn request<T>(device: &File, request: u32, arg: &mut T) -> Result<c_int> {
    try_request(device, request, arg)
        .map_err(|errno| format!("ioctl {request:#x} failed with errno {errno}"))
}

/// Issues ioctl `request` with a pointer to `arg`, and returns its value or the errno.
fn try_request<T>(device: &File, request: u32, arg: &mut T) -> std::result::Result<c_int, i32> {
    // SAFETY: `arg` is valid for the size that `request` encodes, as each caller passes.
    let value = unsafe {
        ioctl(
            device.as_raw_fd(),
            c_ulong::from(request),
            ptr::from_mut(arg),
        )
    };
    if value < 0 { Err(errno()) } else { Ok(value) }
}

fn errno() -> i32 {
    Error::last_os_error().raw_os_error().unwrap_or(0)
}

/// The pins that the kernel holds: `nr_foll_pin_acquired` minus `nr_foll_pin_released`, after
/// folding the per-CPU counters.
fn pins_held() -> Result<i64> {
    fs::write("/proc/sys/vm/stat_refresh", "1")
        .map_err(|error| format!("writing /proc/sys/vm/stat_refresh: {error}"))?;
    let vmstat = fs::read_to_string("/proc/vmstat")
        .map_err(|error| format!("reading /proc/vmstat: {error}"))?;
    let counter = |name: &str| {
        vmstat
            .lines()
            .find_map(|line| line.strip_prefix(name)?.trim().parse::<i64>().ok())
            .ok_or(format!("{name} isn't in /proc/vmstat"))
    };
    Ok(counter("nr_foll_pin_acquired ")? - counter("nr_foll_pin_released ")?)
}

fn expect(condition: bool, what: &str) -> Result {
    if condition {
        Ok(())
    } else {
        Err(format!("expected: {what}"))
    }
}

fn expect_errno<T>(result: std::result::Result<T, i32>, errno: i32, what: &str) -> Result {
    match result {
        Err(error) if error == errno => Ok(()),
        Err(error) => Err(format!("{what} failed with errno {error}, not {errno}")),
        Ok(_) => Err(format!("{what} succeeded")),
    }
}
