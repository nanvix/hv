// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

// The kernel functions that hvdrv calls but are macros or inlines in C, which Rust can't call
// (docs/hvdrv.md): one wrapper each, declared for Rust in helpers.rs.

#include <linux/mm.h>

unsigned long hvdrv_page_to_pfn(struct page *page);

unsigned long hvdrv_page_to_pfn(struct page *page)
{
	return page_to_pfn(page);
}
