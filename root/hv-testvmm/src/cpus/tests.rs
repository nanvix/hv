// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io;

use super::Cpus;

/// The CPUs that the calling thread may run on, read apart from [`Cpus`].
fn allowed() -> Vec<usize> {
    let mut mask = [0_u64; 16];
    // SAFETY: The mask is as large as a `cpu_set_t`, the size that the call gets, and the call only
    // writes it.
    let result =
        unsafe { libc::sched_getaffinity(0, size_of_val(&mask), mask.as_mut_ptr().cast()) };
    assert_eq!(result, 0, "{}", io::Error::last_os_error());
    (0..mask.len() * 64)
        .filter(|cpu| mask[cpu / 64] & 1 << (cpu % 64) != 0)
        .collect()
}

/// The CPU that the calling thread runs on.
fn current() -> usize {
    // SAFETY: The call takes no argument, and reads only the calling CPU's number.
    let cpu = unsafe { libc::sched_getcpu() };
    usize::try_from(cpu).unwrap_or_else(|_| panic!("{}", io::Error::last_os_error()))
}

/// The test's thread moves as the VP's does, through every CPU that it may run on, twice over;
/// with a single CPU, it stays there.
#[test]
fn moves_the_thread_through_its_cpus_in_turn_and_gives_them_back() {
    let before = allowed();
    {
        let mut cpus = Cpus::new().unwrap();
        // It starts on the first, so that its first move takes it to another one.
        assert_eq!(current(), before[0]);
        assert_eq!(cpus.seen(), 1);
        for moves in 1..=2 * before.len() {
            cpus.next().unwrap();
            assert_eq!(current(), before[moves % before.len()], "move {moves}");
            assert_eq!(cpus.seen(), before.len().min(moves + 1), "move {moves}");
        }
        assert_eq!(allowed().len(), 1);
    }
    assert_eq!(allowed(), before);
}
