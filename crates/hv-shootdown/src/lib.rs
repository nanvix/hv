// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's EPT invalidation protocol (docs/PLAN.md §4.3, §4.5; T4): EPT generations, the lazy flush
//! at dispatch, and the shootdowns that unmaps run.
//!
//! Each partition has an EPT generation, which an unmap renews from one global counter once it
//! has removed or narrowed translations. Each CPU publishes the partition that it dispatches, with
//! the generation that it last flushed for it, in one atomic word. A dispatch publishes before it
//! reads the partition's generation, and flushes the partition's translations if it's behind. An
//! unmap renews the generation before it reads each CPU's word, and waits until every CPU
//! dispatches another partition or shows the new generation, kicking those that don't. So either
//! the unmap sees a CPU, or the CPU sees the new generation: once the unmap is done, no CPU that
//! runs the partition can use a translation from before it. CPUs that don't run it may still
//! cache such translations, but their flushed generation is behind, so they flush before they
//! run it again.
//!
//! Deleting a partition retires it. The retirement closes the partition, so that no dispatch
//! reads its generation again, and waits until every CPU dispatches another partition. It then
//! takes a new purge round from a second counter, and has every CPU purge its whole TLB, each
//! showing the last round that it read before its purge. Once every CPU shows the retirement's
//! round or a later one, no CPU caches the partition's translations, so its identifier, and the
//! hardware tags that stand for it, can be reused.
//!
//! The protocol is a VerusSync tokenized state machine ([`protocol`]), whose invariants give T4.
//! Its shared state lives in atomic words ([`words`]).

#![no_std]

pub mod protocol;
pub mod words;
