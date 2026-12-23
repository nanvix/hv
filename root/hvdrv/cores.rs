// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which of the root's online CPUs are threads of one core (`smt.rs`).

/// The first two CPUs below `count` that are both `online` and threads of one core, by the core
/// that `core` gives for each CPU; `None` where every core has at most one thread online.
pub(crate) fn sharing(
    count: u32,
    online: impl Fn(u32) -> bool,
    core: impl Fn(u32) -> u32,
) -> Option<(u32, u32)> {
    for a in (0..count).filter(|&cpu| online(cpu)) {
        for b in (a + 1..count).filter(|&cpu| online(cpu)) {
            if core(a) == core(b) {
                return Some((a, b));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests;
