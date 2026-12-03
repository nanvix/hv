// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

// The kernel functions that hvdrv calls but are macros or inlines in C, which Rust can't call
// (docs/hvdrv.md): one wrapper each, declared for Rust in helpers.rs.

#include <linux/entry-virt.h>
#include <linux/irqflags.h>
#include <linux/mm.h>
#include <linux/preempt.h>
#include <linux/sched/signal.h>

unsigned long hvdrv_page_to_pfn(struct page *page);
void *hvdrv_page_address(struct page *page);
bool hvdrv_fatal_signal_pending(void);
void hvdrv_cond_resched(void);
void hvdrv_preempt_disable(void);
void hvdrv_preempt_enable(void);
void hvdrv_local_irq_disable(void);
void hvdrv_local_irq_enable(void);
void hvdrv_xfer_to_guest_mode_prepare(void);
bool hvdrv_xfer_to_guest_mode_work_pending(void);

unsigned long hvdrv_page_to_pfn(struct page *page)
{
	return page_to_pfn(page);
}

void *hvdrv_page_address(struct page *page)
{
	return page_address(page);
}

bool hvdrv_fatal_signal_pending(void)
{
	return fatal_signal_pending(current);
}

void hvdrv_cond_resched(void)
{
	cond_resched();
}

void hvdrv_preempt_disable(void)
{
	preempt_disable();
}

void hvdrv_preempt_enable(void)
{
	preempt_enable();
}

void hvdrv_local_irq_disable(void)
{
	local_irq_disable();
}

void hvdrv_local_irq_enable(void)
{
	local_irq_enable();
}

void hvdrv_xfer_to_guest_mode_prepare(void)
{
	xfer_to_guest_mode_prepare();
}

bool hvdrv_xfer_to_guest_mode_work_pending(void)
{
	return xfer_to_guest_mode_work_pending();
}
