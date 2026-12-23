// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partitions' core-scheduling cookies (docs/hvdrv.md, "SMT siblings"). Linux runs only threads
//! with the same cookie on a core's threads at once. So while any core has two threads online,
//! hvdrv creates a partition only for a thread whose cookie no other partition has, and runs its
//! VPs only on threads with that cookie: two partitions' VPs never run on a core at once.

use kernel::{
    new_mutex,
    prelude::*,
    sync::{Arc, Mutex},
};

use crate::{helpers, partition::Partition, smt};

/// The calling thread's cookie, or 0 if it has none.
fn thread_cookie() -> c_ulong {
    // SAFETY: It only reads the calling thread's own cookie.
    unsafe { helpers::hvdrv_core_cookie() }
}

/// The cookies that partitions have: no two of them have the same.
#[pin_data]
pub(crate) struct Cookies {
    #[pin]
    taken: Mutex<KVec<c_ulong>>,
}

impl Cookies {
    pub(crate) fn new() -> Result<Arc<Self>> {
        Arc::pin_init(
            pin_init!(Self { taken <- new_mutex!(KVec::new()) }),
            GFP_KERNEL,
        )
    }

    /// Takes the calling thread's cookie for a new partition: `None` if the thread has none, or if
    /// another partition has it. The check and the entry are under one hold of the lock.
    pub(crate) fn take(cookies: &Arc<Self>) -> Result<Option<Cookie>> {
        let number = thread_cookie();
        let mut taken = cookies.taken.lock();
        if number == 0 || taken.contains(&number) {
            return Ok(None);
        }
        taken.push(number, GFP_KERNEL)?;
        drop(taken);
        Ok(Some(Cookie {
            number,
            cookies: cookies.clone(),
        }))
    }
}

/// A partition's cookie, which no other partition gets until this goes.
///
/// It's the number by which Linux compares threads' cookies. Linux gives a number again once no
/// thread has it, which can be while the partition lives on: its creator took another cookie, or
/// another process holds its file. The number's new threads then can't create a partition, since
/// this one still has it, so no other partition's VPs ever run under it: a reused number can refuse
/// a VMM, but not put two partitions under one cookie.
pub(crate) struct Cookie {
    number: c_ulong,
    cookies: Arc<Cookies>,
}

impl Drop for Cookie {
    fn drop(&mut self) {
        let mut taken = self.cookies.taken.lock();
        if let Some(position) = taken.iter().position(|&number| number == self.number) {
            let _ = taken.remove(position);
        }
    }
}

impl Partition {
    /// Whether the partition's VPs may run on the calling thread: while any core has two threads
    /// online, only under the partition's cookie. The run loop asks right before each dispatch,
    /// with interrupts disabled, since another thread can change this one's cookie, and a CPU can
    /// come online, between two of them. A dispatch that an older check allowed doesn't outlast
    /// either change: Linux interrupts the CPU whose thread's cookie changes, and `online`
    /// (`run.rs`) every CPU, before the new one runs user tasks.
    pub(crate) fn may_run(&self) -> bool {
        let same = |cookie: &Cookie| cookie.number == thread_cookie();
        smt::allows(self.cookie.as_ref().is_some_and(same))
    }
}
