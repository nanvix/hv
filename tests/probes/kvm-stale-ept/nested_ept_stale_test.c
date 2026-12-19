// SPDX-License-Identifier: MIT OR GPL-2.0-only
// Copyright(c) The Maintainers of Nanvix.

/*
 * Checks that L1's INVEPT drops a translation that L1 removed from an EPT
 * table which KVM has just started to shadow.
 *
 * In each round, L1 builds a fresh last-level EPT table at the start of a
 * fresh 2 MiB region of its memory, maps one L2 page through it, and runs L2,
 * which reads the page, so that KVM shadows the table and write-protects it.
 * L1 then clears the table's entry, executes a single-context INVEPT, and runs
 * L2 again, which must take an EPT violation. A round in which L2 reads the
 * page instead is stale, and L1 retries it after an all-context INVEPT.
 *
 * KVM on Hyper-V fails it. Its remote TLB flush there, by hypercall
 * (hv_flush_remote_tlbs*()), covers only the EPT root that each vCPU loaded
 * last (hv_track_root_tdp()), and a vCPU that runs L2 has loaded L2's root.
 * So the write protection of the table doesn't reach L1's root, L1's write to
 * the table doesn't fault, and KVM doesn't resync its shadow at the INVEPT.
 * -p parks a second vCPU in L1, which puts L1's root among those flushed.
 */
#include <linux/sizes.h>

#include "test_util.h"
#include "kvm_util.h"
#include "processor.h"
#include "vmx.h"

#define TABLES_SLOT	1
/* L1's memory for the rounds' EPT tables, which L1 maps one-to-one. */
#define TABLES_GPA	(4ULL << 30)
/* Round i maps L2's page at WINDOW_GPA + i * 2 MiB, at the same L1 GVA. */
#define WINDOW_GPA	(8ULL << 30)
/* The window has one page directory. */
#define MAX_ROUNDS	512

#define SENTINEL	0x5e571e5e571e5e57ULL
#define EPT_RWX		0x7ULL
#define EPT_MT_WB	(6ULL << 3)
#define INVEPT_SINGLE	1
#define INVEPT_GLOBAL	2

static struct {
	uint64_t pd;		/* the window's page directory, which L1 writes */
	uint64_t data_gpa;	/* the page that L2 reads, which holds SENTINEL */
	int rounds;
	int stale;		/* rounds in which L2 read the page after INVEPT */
	int stale_global;	/* ... and after an all-context INVEPT too */
	int first_stale;
} repro;

#define L2_STACK_WORDS	64
static uint64_t l2_stack[L2_STACK_WORDS];
static volatile uint64_t l2_addr, l2_value;

static void l2_code(void)
{
	l2_value = *(volatile uint64_t *)l2_addr;
	vmcall();
}

static void invept(uint64_t type, uint64_t eptp)
{
	struct {
		uint64_t eptp, gpa;
	} desc = { eptp, 0 };
	uint8_t fail;

	__asm__ __volatile__("invept %[desc], %[type]; setna %[fail]"
			     : [fail]"=q"(fail)
			     : [desc]"m"(desc), [type]"r"(type)
			     : "cc", "memory");
	GUEST_ASSERT(!fail);
}

/* Runs L2 from its start, to read the page at @addr, and returns the exit reason. */
static uint32_t run_l2(uint64_t addr, bool launch)
{
	l2_addr = addr;
	l2_value = 0;
	GUEST_ASSERT(!vmwrite(GUEST_RIP, (uint64_t)l2_code));
	GUEST_ASSERT(!vmwrite(GUEST_RSP, (uint64_t)&l2_stack[L2_STACK_WORDS]));
	GUEST_ASSERT(!(launch ? vmlaunch() : vmresume()));
	return vmreadz(VM_EXIT_REASON);
}

/*
 * Runs L2 to read the page at @addr, which L1 has unmapped, and returns whether
 * L2 read it, rather than take an EPT violation at @addr.
 */
static bool reads_unmapped(uint64_t addr)
{
	if (run_l2(addr, false) == EXIT_REASON_EPT_VIOLATION) {
		GUEST_ASSERT_EQ(vmreadz(GUEST_PHYSICAL_ADDRESS), addr);
		return false;
	}
	GUEST_ASSERT_EQ(vmreadz(VM_EXIT_REASON), EXIT_REASON_VMCALL);
	GUEST_ASSERT_EQ(l2_value, SENTINEL);
	return true;
}

static void l1_code(struct vmx_pages *vmx)
{
	uint64_t *pd = (uint64_t *)repro.pd;
	uint64_t eptp;
	int i;

	GUEST_ASSERT(prepare_for_vmx_operation(vmx));
	GUEST_ASSERT(load_vmcs(vmx));
	prepare_vmcs(vmx, l2_code, &l2_stack[L2_STACK_WORDS]);
	eptp = vmreadz(EPT_POINTER);

	for (i = 0; i < repro.rounds; i++) {
		uint64_t table = TABLES_GPA + i * SZ_2M;
		uint64_t *pt = (uint64_t *)table;
		uint64_t addr = WINDOW_GPA + i * SZ_2M;

		WRITE_ONCE(pt[0], repro.data_gpa | EPT_MT_WB | EPT_RWX);
		WRITE_ONCE(pd[i], table | EPT_RWX);
		GUEST_ASSERT_EQ(run_l2(addr, !i), EXIT_REASON_VMCALL);
		GUEST_ASSERT_EQ(l2_value, SENTINEL);

		WRITE_ONCE(pt[0], 0);
		invept(INVEPT_SINGLE, eptp);
		if (!reads_unmapped(addr))
			continue;
		if (!repro.stale++)
			repro.first_stale = i;

		invept(INVEPT_GLOBAL, 0);
		if (reads_unmapped(addr))
			repro.stale_global++;
	}
	GUEST_DONE();
}

static void parked_code(void)
{
	GUEST_SYNC(0);
}

static uint64_t run_vm(enum vm_mem_backing_src_type src, int rounds, bool park)
{
	struct kvm_vcpu *vcpus[2];
	vm_vaddr_t vmx_gva, data;
	uint64_t *pml4, *pdpt;
	struct kvm_vm *vm;
	struct ucall uc;
	uint64_t pages_2m;

	vm = __vm_create_with_vcpus(VM_SHAPE_DEFAULT, park ? 2 : 1, 64, l1_code, vcpus);
	vm_enable_tdp(vm);
	vcpu_alloc_vmx(vm, &vmx_gva);
	vcpu_args_set(vcpus[0], 1, vmx_gva);

	data = vm_vaddr_alloc_page(vm);
	*(uint64_t *)addr_gva2hva(vm, data) = SENTINEL;
	repro.data_gpa = addr_gva2gpa(vm, data);
	repro.pd = vm_vaddr_alloc_page(vm);
	memset(addr_gva2hva(vm, repro.pd), 0, PAGE_SIZE);
	repro.rounds = rounds;
	repro.stale = 0;
	repro.stale_global = 0;
	repro.first_stale = -1;
	sync_global_to_guest(vm, repro);

	vm_userspace_mem_region_add(vm, src, TABLES_GPA, TABLES_SLOT,
				    rounds * SZ_2M / PAGE_SIZE, 0);
	virt_map_level(vm, TABLES_GPA, TABLES_GPA, rounds * SZ_2M, PG_LEVEL_2M);
	virt_map_level(vm, WINDOW_GPA, WINDOW_GPA, rounds * SZ_2M, PG_LEVEL_2M);

	/*
	 * L2 runs on L1's page tables, in memslot 0, which L2's EPT maps
	 * one-to-one. The window's page directory is L1's to fill.
	 */
	tdp_identity_map_default_memslots(vm);
	pml4 = addr_gpa2hva(vm, vm->stage2_mmu.pgd);
	pdpt = addr_gpa2hva(vm, PTE_GET_PA(pml4[0]));
	TEST_ASSERT(!pdpt[WINDOW_GPA >> 30], "The window's PDPT entry is in use");
	pdpt[WINDOW_GPA >> 30] = addr_gva2gpa(vm, repro.pd) | EPT_RWX;

	if (park) {
		vcpu_arch_set_entry_point(vcpus[1], parked_code);
		vcpu_run(vcpus[1]);
		TEST_ASSERT_EQ(get_ucall(vcpus[1], &uc), UCALL_SYNC);
	}

	vcpu_run(vcpus[0]);
	switch (get_ucall(vcpus[0], &uc)) {
	case UCALL_DONE:
		break;
	case UCALL_ABORT:
		REPORT_GUEST_ASSERT(uc);
		/* NOT REACHED */
	default:
		TEST_FAIL("Unexpected ucall %lu", uc.cmd);
	}

	sync_global_from_guest(vm, repro);
	pages_2m = vm_get_stat(vm, pages_2m);
	kvm_vm_free(vm);
	return pages_2m;
}

static void help(const char *name)
{
	printf("usage: %s [-p] [-r rounds] [-s backing] [-v VMs]\n"
	       " -p: park a second vCPU in L1\n"
	       " -r: rounds per VM, at most %d (default: 256)\n"
	       " -s: the backing of the rounds' EPT tables (default: anonymous_thp)\n"
	       " -v: VMs, one after another (default: 4)\n",
	       name, MAX_ROUNDS);
}

int main(int argc, char *argv[])
{
	enum vm_mem_backing_src_type src = VM_MEM_SRC_ANONYMOUS_THP;
	int rounds = 256, vms = 4, stale = 0, stale_global = 0;
	bool park = false;
	uint64_t pages_2m;
	int i, opt;

	while ((opt = getopt(argc, argv, "hpr:s:v:")) != -1) {
		switch (opt) {
		case 'p':
			park = true;
			break;
		case 'r':
			rounds = atoi_positive("Rounds", optarg);
			break;
		case 's':
			src = parse_backing_src_type(optarg);
			break;
		case 'v':
			vms = atoi_positive("VMs", optarg);
			break;
		default:
			help(argv[0]);
			exit(opt == 'h' ? KSFT_PASS : KSFT_FAIL);
		}
	}
	TEST_ASSERT(rounds <= MAX_ROUNDS, "At most %d rounds per VM", MAX_ROUNDS);
	TEST_REQUIRE(kvm_cpu_has(X86_FEATURE_VMX));
	TEST_REQUIRE(kvm_cpu_has_ept());

	pr_info("%d VMs of %d rounds, EPT tables in %s memory, %s\n", vms,
		rounds, vm_mem_backing_src_alias(src)->name,
		park ? "a second vCPU parked in L1" : "one vCPU");
	for (i = 0; i < vms; i++) {
		pages_2m = run_vm(src, rounds, park);
		pr_info("VM %d: %d of %d rounds stale (%d after an all-context INVEPT too), the first in round %d; 2 MiB mappings at the end: %lu\n",
			i, repro.stale, rounds, repro.stale_global,
			repro.first_stale, pages_2m);
		stale += repro.stale;
		stale_global += repro.stale_global;
	}
	pr_info("Stale: %d of %d rounds (%d after an all-context INVEPT too)\n",
		stale, vms * rounds, stale_global);
	return stale ? KSFT_FAIL : KSFT_PASS;
}
