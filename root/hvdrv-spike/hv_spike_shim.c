// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

// Kernel APIs that are static inline functions or macros, which neither kernel::bindings nor the
// kernel crate's helpers cover in 6.18, for the module's Rust code (shim.rs).

#include <linux/irqflags.h>
#include <linux/mm.h>
#include <linux/preempt.h>

unsigned long hv_spike_page_to_pfn(struct page *page);
unsigned int hv_spike_folio_order(struct page *page);
void hv_spike_preempt_disable(void);
void hv_spike_preempt_enable(void);
unsigned long hv_spike_irq_save(void);
void hv_spike_irq_restore(unsigned long flags);

unsigned long hv_spike_page_to_pfn(struct page *page)
{
	return page_to_pfn(page);
}

unsigned int hv_spike_folio_order(struct page *page)
{
	return folio_order(page_folio(page));
}

void hv_spike_preempt_disable(void)
{
	preempt_disable();
}

void hv_spike_preempt_enable(void)
{
	preempt_enable();
}

unsigned long hv_spike_irq_save(void)
{
	unsigned long flags;

	local_irq_save(flags);
	return flags;
}

void hv_spike_irq_restore(unsigned long flags)
{
	local_irq_restore(flags);
}
