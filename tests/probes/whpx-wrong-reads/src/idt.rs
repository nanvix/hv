// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! L1's exceptions. Each is reported with its frame and the 16 bytes at RIP, read when it's taken
//! and again once the text reads right, or after 100 ms: code that can't fault, whose bytes read
//! wrong and then right, is the platform's signature (docs/testing.md). The CPU then starts its
//! checks again on a fresh stack, or, before the run's clock starts, the run fails.

use core::arch::{asm, global_asm};
use core::fmt;
use core::sync::atomic::AtomicU8;
use core::sync::atomic::Ordering::Relaxed;

use crate::stats::{self, STATS};
use crate::time::{self, Us};
use crate::{MAX_CPUS, check, say, serial};

/// The end of the RAM below 4 GiB that QEMU's q35 gives a guest of 4 GiB, where the probe reads the
/// bytes at RIP.
const RAM_END: u64 = 0x8000_0000;

#[repr(C, align(4096))]
struct Idt([u64; 512]);

static mut IDT: Idt = Idt([0; 512]);
/// How many exceptions each CPU is in: 1 while it reports one, more if its report takes others.
static DEPTH: [AtomicU8; MAX_CPUS] = [const { AtomicU8::new(0) }; MAX_CPUS];

unsafe extern "C" {
    fn exception_stubs();
}

/// Points the IDT's 32 exception gates at their stubs, and loads it.
pub fn init() {
    let idt = (&raw mut IDT).cast::<u64>();
    for vector in 0..32 {
        let handler = exception_stubs as *const () as u64 + 16 * vector as u64;
        let low = (handler & 0xffff) | 0x08 << 16 | 0x8e << 40 | (handler >> 16 & 0xffff) << 48;
        // SAFETY: the IDT holds two words for each of 256 vectors.
        unsafe {
            idt.add(2 * vector).write(low);
            idt.add(2 * vector + 1).write(handler >> 32);
        }
    }
    load();
}

/// Loads the IDT on this CPU.
pub fn load() {
    let mut pointer = [0u8; 10];
    pointer[..2].copy_from_slice(&4095u16.to_le_bytes());
    pointer[2..].copy_from_slice(&((&raw const IDT) as u64).to_le_bytes());
    // SAFETY: the IDT is static, and its gates point at the stubs below.
    unsafe { asm!("lidt [{}]", in(reg) pointer.as_ptr(), options(nostack, preserves_flags)) };
}

/// The 16 bytes at `address`, where they lie in RAM.
#[derive(PartialEq)]
struct At(Option<[u8; 16]>);

impl At {
    fn read(address: u64) -> Self {
        let bytes = (address < RAM_END - 16).then(|| {
            core::array::from_fn(|i| {
                let byte: u8;
                // SAFETY: the byte lies in RAM, which the page tables map. One MOV reads it, as the
                // checks read their words, so the self-test's write to the copy can't race it.
                unsafe {
                    asm!("mov {}, byte ptr [{}]", out(reg_byte) byte, in(reg) address + i as u64,
                        options(nostack, preserves_flags, readonly));
                }
                byte
            })
        });
        Self(bytes)
    }
}

impl fmt::Display for At {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.0 {
            Some(bytes) => bytes.iter().try_for_each(|byte| write!(f, "{byte:02x}")),
            None => write!(f, "none"),
        }
    }
}

/// The 16 bytes at a report's RIP: as they read first, and `after` ticks later, beside the copy's.
struct RipBytes {
    taken: At,
    later: At,
    after: u64,
    copy: At,
}

impl RipBytes {
    /// Reads the bytes at `rip`, and again once the text past its first page reads as its copy, or
    /// after SETTLE_MS. What makes code read wrong may do so to the report's own code too, so the
    /// report runs only then, and the second read shows whether the first was a transient one.
    #[inline(always)]
    fn read(rip: u64) -> Self {
        let (start, taken) = (time::rdtsc(), At::read(rip));
        loop {
            let after = time::rdtsc() - start;
            if check::rest_right() || after >= time::ms(check::SETTLE_MS) {
                return Self {
                    taken,
                    later: At::read(rip),
                    after,
                    copy: check::copy_of(rip).map_or(At(None), At::read),
                };
            }
        }
    }
}

impl fmt::Display for RipBytes {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (taken, later, copy) = (&self.taken, &self.later, &self.copy);
        let same = if taken == later {
            "the same"
        } else {
            "they differ"
        };
        let after = Us(self.after);
        write!(
            f,
            "rip-when-taken={taken} rip-later={later} later-us={after} ({same}) copy={copy}"
        )
    }
}

/// Whether the CPU pushes an error code for exception `vector`.
fn has_error(vector: usize) -> bool {
    matches!(vector, 8 | 10..=14 | 17 | 21 | 29 | 30)
}

/// Where the stubs enter Rust, for exception `vector`, whose frame the CPU pushed at `frame`. It lies
/// with them in the text's first page, and in a release build it calls nothing until the rest of the
/// text is right (`RipBytes::read`).
#[unsafe(link_section = ".text.boot")]
extern "C" fn enter(vector: usize, frame: *const u64) -> ! {
    // SAFETY: the CPU pushed RIP first, after an error code for the vectors that have one.
    let rip = unsafe { frame.add(usize::from(has_error(vector))).read() };
    exception(vector, frame, RipBytes::read(rip))
}

/// Reports exception `vector`, whose frame the CPU pushed at `frame`, with the bytes at its RIP, and
/// starts the CPU's checks again: if the run's time is up, its next tick stops it, or, if it was
/// ending the run, goes on with that. The run ends instead if its clock is yet to start, as the
/// boot's work is then undone. A CPU that has stopped stays stopped, as what it does then comes
/// after the run. An exception in the report stops the CPU, after a line that says so unless that
/// line takes another, and ends the run if the CPU was ending it.
fn exception(vector: usize, frame: *const u64, bytes: RipBytes) -> ! {
    let cpu = crate::cpu();
    if stats::stopped(cpu) {
        stats::stop(cpu);
    }
    stats::found();
    STATS[cpu].exceptions.fetch_add(1, Relaxed);
    let depth = DEPTH[cpu].fetch_add(1, Relaxed);
    if depth > 0 {
        if depth == 1 {
            serial::release(cpu);
            say!("wrr: exception cpu={cpu} vector={vector} in its report: the CPU stops");
        } else {
            serial::free(cpu);
        }
        if !stats::started() || stats::ends(cpu) {
            serial::exit(false);
        }
        stats::stop(cpu);
    }
    let cr2: u64;
    // SAFETY: reading CR2 has no effects.
    unsafe { asm!("mov {}, cr2", out(reg) cr2, options(nomem, nostack, preserves_flags)) };
    let error = has_error(vector);
    // SAFETY: the CPU pushed RIP, CS, RFLAGS, RSP, and SS, after an error code for the vectors
    // that have one.
    let [rip, cs, rflags, rsp] =
        core::array::from_fn(|i| unsafe { frame.add(usize::from(error) + i).read() });
    let code = if error {
        // SAFETY: as above.
        unsafe { frame.read() }
    } else {
        0
    };
    serial::release(cpu);
    say!(
        "wrr: exception cpu={cpu} vector={vector} error={code:#x} rip={rip:#x} cs={cs:#x} \
         rflags={rflags:#x} rsp={rsp:#x} cr2={cr2:#x}"
    );
    say!("wrr: exception cpu={cpu} {bytes}");
    DEPTH[cpu].store(0, Relaxed);
    if !stats::started() {
        serial::exit(false);
    }
    crate::restart(cpu)
}

/// Reports CPU `cpu`'s L2 exit other than a VMMCALL, such as an exception that L1 intercepts, by
/// its code, information words and RIP, with the bytes there, which L1's map has too.
pub fn l2_exit(cpu: usize, [code, info1, info2, rip, _]: [u64; 5]) {
    let bytes = RipBytes::read(rip);
    stats::found();
    STATS[cpu].exceptions.fetch_add(1, Relaxed);
    say!("wrr: l2-exit cpu={cpu} code={code:#x} info1={info1:#x} info2={info2:#x} rip={rip:#x}");
    say!("wrr: l2-exit cpu={cpu} {bytes}");
}

global_asm!(
    r#"
    .section .text.boot, "ax"
    /* One 16-byte stub for each exception: its return address gives the vector. */
    .balign 16
    .global exception_stubs
exception_stubs:
    .rept 32
    .balign 16
    call exception_common
    .endr
exception_common:
    cld                             /* the gate leaves DF alone, and wrong bytes may have set it */
    pop rdi
    lea rax, [rip + exception_stubs]
    sub rdi, rax
    shr rdi, 4
    mov rsi, rsp
    and rsp, -16
    call {enter}
    ud2
"#,
    enter = sym enter,
);
