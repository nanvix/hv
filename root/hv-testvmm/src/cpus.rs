// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUs that the map stress moves the VP's thread between: those that the thread may run on
//! when the stress starts, which a partition's `vp_cpus` sets (docs/hvctl.md).

#[cfg(target_os = "linux")]
pub(crate) use linux::Cpus;
#[cfg(not(target_os = "linux"))]
pub(crate) use other::Cpus;

#[cfg(target_os = "linux")]
mod linux {
    use std::collections::BTreeSet;
    use std::io;

    use anyhow::{Context, Result, ensure};

    /// A CPU mask as large as the kernel's `cpu_set_t`: 1024 CPUs.
    type Mask = [u64; 16];

    const _: () = assert!(size_of::<Mask>() == size_of::<libc::cpu_set_t>());

    /// The CPUs that the calling thread may run on, and those that it ran on since.
    pub(crate) struct Cpus {
        allowed: Vec<usize>,
        next: usize,
        seen: BTreeSet<usize>,
    }

    impl Cpus {
        pub(crate) fn new() -> Result<Self> {
            let mut mask: Mask = [0; 16];
            // SAFETY: The mask is as large as a `cpu_set_t`, the size that the call gets, and the
            // call only writes it.
            let result =
                unsafe { libc::sched_getaffinity(0, size_of::<Mask>(), mask.as_mut_ptr().cast()) };
            if result != 0 {
                let error = io::Error::last_os_error();
                return Err(error).context("failed to read the CPUs of the VP's thread");
            }
            let allowed: Vec<_> = (0..mask.len() * 64)
                .filter(|cpu| mask[cpu / 64] & 1 << (cpu % 64) != 0)
                .collect();
            ensure!(!allowed.is_empty(), "the VP's thread may run on no CPU");
            let mut cpus = Self {
                allowed,
                next: 0,
                seen: BTreeSet::new(),
            };
            cpus.note();
            Ok(cpus)
        }

        /// Moves the calling thread to the next of its CPUs, in turn, and notes the CPU that it
        /// runs on then.
        pub(crate) fn next(&mut self) -> Result<()> {
            let cpu = self.allowed[self.next % self.allowed.len()];
            self.next += 1;
            let mut mask: Mask = [0; 16];
            mask[cpu / 64] |= 1 << (cpu % 64);
            // SAFETY: As in `new`: the call reads the mask, as large as a `cpu_set_t`.
            let result =
                unsafe { libc::sched_setaffinity(0, size_of::<Mask>(), mask.as_ptr().cast()) };
            if result != 0 {
                let error = io::Error::last_os_error();
                return Err(error)
                    .with_context(|| format!("failed to move the VP's thread to {cpu}"));
            }
            self.note();
            Ok(())
        }

        /// Notes the CPU that the calling thread runs on.
        fn note(&mut self) {
            // SAFETY: The call takes no argument, and reads only the calling CPU's number.
            if let Ok(now) = usize::try_from(unsafe { libc::sched_getcpu() }) {
                self.seen.insert(now);
            }
        }

        /// How many CPUs the thread ran on since [`Cpus::new`], as it moved.
        pub(crate) fn seen(&self) -> usize {
            self.seen.len()
        }
    }
}

#[cfg(not(target_os = "linux"))]
mod other {
    use anyhow::Result;

    /// Off Linux, where hv-testvmm runs only its tests, on libhv's fake hv, the thread stays where
    /// it is.
    pub(crate) struct Cpus;

    impl Cpus {
        pub(crate) fn new() -> Result<Self> {
            Ok(Self)
        }

        pub(crate) fn next(&mut self) -> Result<()> {
            Ok(())
        }

        pub(crate) fn seen(&self) -> usize {
            1
        }
    }
}
