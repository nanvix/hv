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
    first(count, online, |a, b| core(a) == core(b))
}

/// The first two such CPUs that the kernel doesn't pair: that aren't both in the other's sibling
/// mask, as `sibling` tells of its second CPU and its first one's mask.
pub(crate) fn unpaired(
    count: u32,
    online: impl Fn(u32) -> bool,
    core: impl Fn(u32) -> u32,
    sibling: impl Fn(u32, u32) -> bool,
) -> Option<(u32, u32)> {
    first(count, online, |a, b| {
        core(a) == core(b) && !(sibling(a, b) && sibling(b, a))
    })
}

/// The first two CPUs below `count` that are both `online`, and that `matches`.
fn first(
    count: u32,
    online: impl Fn(u32) -> bool,
    matches: impl Fn(u32, u32) -> bool,
) -> Option<(u32, u32)> {
    for a in (0..count).filter(|&cpu| online(cpu)) {
        for b in (a + 1..count).filter(|&cpu| online(cpu)) {
            if matches(a, b) {
                return Some((a, b));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests;
