// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

// The kernel functions that hvdrv calls but are macros or inlines in C, which Rust can't call
// (docs/hvdrv.md): one wrapper each, declared for Rust in helpers.rs.

#include <linux/cpumask.h>
#include <linux/entry-virt.h>
#include <linux/irqflags.h>
#include <linux/mm.h>
#include <linux/preempt.h>
#include <linux/sched.h>
#include <linux/sched/signal.h>
#include <linux/shmem_fs.h>
#include <linux/topology.h>
#include <linux/wait.h>
#include <asm/processor.h>

unsigned long hvdrv_page_to_pfn(struct page *page);
void *hvdrv_page_address(struct page *page);
bool hvdrv_vma_is_anonymous(struct vm_area_struct *vma);
bool hvdrv_vma_is_shmem(struct vm_area_struct *vma);
bool hvdrv_vma_is_sealed(struct vm_area_struct *vma);
bool hvdrv_fatal_signal_pending(void);
void hvdrv_cond_resched(void);
void hvdrv_preempt_disable(void);
void hvdrv_preempt_enable(void);
void hvdrv_local_irq_disable(void);
void hvdrv_local_irq_enable(void);
void hvdrv_xfer_to_guest_mode_prepare(void);
bool hvdrv_xfer_to_guest_mode_work_pending(void);
void hvdrv_init_waitqueue_head(struct wait_queue_head *wq_head);
void hvdrv_init_sleepers(struct wait_queue_head *wq_head);
bool hvdrv_cpu_online(unsigned int cpu);
unsigned int hvdrv_core(unsigned int cpu);
bool hvdrv_sibling(unsigned int cpu, unsigned int other);
unsigned long hvdrv_core_cookie(void);

unsigned long hvdrv_page_to_pfn(struct page *page)
{
	return page_to_pfn(page);
}

void *hvdrv_page_address(struct page *page)
{
	return page_address(page);
}

bool hvdrv_vma_is_anonymous(struct vm_area_struct *vma)
{
	return vma_is_anonymous(vma);
}

// `shmem_file` of the VMA's file: the kernel's `vma_is_shmem` isn't exported to modules.
bool hvdrv_vma_is_shmem(struct vm_area_struct *vma)
{
	return shmem_file(vma->vm_file);
}

bool hvdrv_vma_is_sealed(struct vm_area_struct *vma)
{
	return vma->vm_flags & VM_SEALED;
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

// With the lock class that the macro defines for hvdrv's queues.
void hvdrv_init_waitqueue_head(struct wait_queue_head *wq_head)
{
	init_waitqueue_head(wq_head);
}

// With a lock class of its own, for the CPUs' sleepers: waking them takes a VP's queue's lock
// while it holds theirs (halt.rs).
void hvdrv_init_sleepers(struct wait_queue_head *wq_head)
{
	init_waitqueue_head(wq_head);
}

bool hvdrv_cpu_online(unsigned int cpu)
{
	return cpu_online(cpu);
}

// The CPU's core: its x2APIC ID above the bits that number a core's threads.
unsigned int hvdrv_core(unsigned int cpu)
{
	return cpu_data(cpu).topo.apicid >> topology_get_domain_shift(TOPO_CORE_DOMAIN);
}

// Whether the CPU's sibling mask, by which the kernel's core scheduling goes, has the other one.
bool hvdrv_sibling(unsigned int cpu, unsigned int other)
{
	return cpumask_test_cpu(other, topology_sibling_cpumask(cpu));
}

// The calling thread's core-scheduling cookie: 0 if it has none, and always in a kernel without core
// scheduling.
unsigned long hvdrv_core_cookie(void)
{
#ifdef CONFIG_SCHED_CORE
	return READ_ONCE(current->core_cookie);
#else
	return 0;
#endif
}
