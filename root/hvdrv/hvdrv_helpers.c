// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

// The kernel functions that hvdrv calls but are macros or inlines in C, which Rust can't call
// (docs/hvdrv.md): one wrapper each, declared for Rust in helpers.rs.

#include <linux/mm.h>
#include <linux/sched/signal.h>

unsigned long hvdrv_page_to_pfn(struct page *page);
bool hvdrv_fatal_signal_pending(void);

unsigned long hvdrv_page_to_pfn(struct page *page)
{
	return page_to_pfn(page);
}

bool hvdrv_fatal_signal_pending(void)
{
	return fatal_signal_pending(current);
}
