// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUs that the map stress moves the VP's thread between: those that the thread may run on
//! when the stress starts, which a partition's `vp_cpus` sets (docs/hvctl.md).

#[cfg(target_os = "linux")]
pub(crate) use linux::Cpus;
#[cfg(not(target_os = "linux"))]
pub(crate) use other::Cpus;

#[cfg(all(test, target_os = "linux"))]
mod tests;

#[cfg(target_os = "linux")]
mod linux {
    use std::collections::BTreeSet;
    use std::io;

    use anyhow::{Context, Result, ensure};

    /// A CPU mask as large as the kernel's `cpu_set_t`: 1024 CPUs.
    type Mask = [u64; 16];

    const _: () = assert!(size_of::<Mask>() == size_of::<libc::cpu_set_t>());

    /// The CPUs that the calling thread may run on, which it moves between in turn, and those that
    /// it ran on since; once dropped, the thread may run on all of them again.
    pub(crate) struct Cpus {
        /// The thread's CPUs before [`Cpus::new`].
        original: Mask,
        allowed: Vec<usize>,
        /// The index in `allowed` of the CPU that the thread moves to next.
        next: usize,
        seen: BTreeSet<usize>,
    }

    impl Cpus {
        /// Moves the calling thread to the first of the CPUs that it may run on, so that its first
        /// move, at [`Cpus::next`], takes it to another one, if it has one.
        pub(crate) fn new() -> Result<Self> {
            let mut original: Mask = [0; 16];
            // SAFETY: The mask is as large as a `cpu_set_t`, the size that the call gets, and the
            // call only writes it.
            let result = unsafe {
                libc::sched_getaffinity(0, size_of::<Mask>(), original.as_mut_ptr().cast())
            };
            if result != 0 {
                let error = io::Error::last_os_error();
                return Err(error).context("failed to read the CPUs of the VP's thread");
            }
            let allowed: Vec<_> = (0..original.len() * 64)
                .filter(|cpu| original[cpu / 64] & 1 << (cpu % 64) != 0)
                .collect();
            ensure!(!allowed.is_empty(), "the VP's thread may run on no CPU");
            let mut cpus = Self {
                original,
                allowed,
                next: 0,
                seen: BTreeSet::new(),
            };
            cpus.next()?;
            Ok(cpus)
        }

        /// Moves the calling thread to the next of its CPUs, in turn, and notes the CPU that it
        /// runs on then.
        pub(crate) fn next(&mut self) -> Result<()> {
            let cpu = self.allowed[self.next];
            self.next = (self.next + 1) % self.allowed.len();
            let mut mask: Mask = [0; 16];
            mask[cpu / 64] |= 1 << (cpu % 64);
            set(&mask).with_context(|| format!("failed to move the VP's thread to CPU {cpu}"))?;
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

    impl Drop for Cpus {
        /// Gives the thread back the CPUs that it had before [`Cpus::new`], on every return of the
        /// stress, so that a later stress on the same thread, and the threads that it starts, find
        /// them all.
        fn drop(&mut self) {
            // Drop can't report an error: a thread that fails to get its CPUs back stays on one of
            // them, and runs on correctly.
            let _ = set(&self.original);
        }
    }

    /// Sets the CPUs that the calling thread may run on.
    fn set(mask: &Mask) -> io::Result<()> {
        // SAFETY: The mask is as large as a `cpu_set_t`, the size that the call gets, and the call
        // only reads it.
        let result = unsafe { libc::sched_setaffinity(0, size_of::<Mask>(), mask.as_ptr().cast()) };
        if result == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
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
