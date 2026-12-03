/* Copyright(c) The Maintainers of Nanvix. */
/* Licensed under the MIT License. */

/*
 * The payload's link layout: a static executable that runs at VIRT_BASE, in the top 2 GiB that the
 * kernel code model addresses, wherever it sits in physical memory, because its entry code maps it
 * there. QEMU's PVH loader puts it at PHYS_BASE, its preferred physical address. The Linux setup
 * sector sits right below, so the loadable segments, laid out by physical address, form a bzImage.
 */
VIRT_BASE = 0xffffffff80000000;
PHYS_BASE = 0x200000;

ENTRY(pvh_start)

PHDRS
{
    setup PT_LOAD FLAGS(4);  /* R */
    text PT_LOAD FLAGS(5);   /* R X */
    rodata PT_LOAD FLAGS(4); /* R */
    data PT_LOAD FLAGS(6);   /* R W */
    note PT_NOTE FLAGS(4);
}

SECTIONS
{
    . = VIRT_BASE - 0x1000;
    .setup : AT(PHYS_BASE - 0x1000) { KEEP(*(.setup)) } :setup

    . = VIRT_BASE;
    __image_start = .;
    /* The Linux entry points come first: the 32-bit one at 0, and the 64-bit one at 0x200. */
    .text : AT(PHYS_BASE) { KEEP(*(.text.head)) *(.text.boot) *(.text .text.*) } :text

    /* Each permission starts on a new page, through alignments of their own, as in hv's layout. */
    . = ALIGN(4K);
    .rodata : {
        *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*)
        /* The guarded instructions, for the exception handler (catch.rs). */
        . = ALIGN(8);
        __extable_start = .;
        KEEP(*(.extable))
        __extable_end = .;
    } :rodata
    .got : { *(.got .got.*) } :rodata
    .note.Xen : { KEEP(*(.note.Xen)) } :rodata :note

    . = ALIGN(4K);
    .data : {
        *(.data .data.*)
        /* The file holds every 16-byte unit that LINUX_SYSSIZE counts, as a bzImage's does. */
        . = ALIGN(16);
        __data_end = .;
    } :data
    .bss : {
        __bss_start = .;
        *(.bss .bss.*) *(COMMON)
        __bss_end = .;
    } :data
    __image_end = .;

    /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}

ASSERT(SIZEOF(.setup) == 0x1000, "the setup sector must fill the 0x1000 bytes that setup_sects says")
ASSERT(linux_start64 == __image_start + 0x200, "the 64-bit Linux entry must be 0x200 into the image")
ASSERT(ap_trampoline_end - ap_trampoline <= 0x1000, "the AP trampoline must fit in the page it's copied to")

/* The physical addresses that the 32-bit PVH code uses, before paging maps the image. */
PVH_ENTRY = ABSOLUTE(pvh_start) - VIRT_BASE + PHYS_BASE;
BOOT_DATA_PHYS = ABSOLUTE(boot_data) - VIRT_BASE + PHYS_BASE;
/* The 2 MiB pages that map the image. */
IMAGE_PAGES = (ABSOLUTE(__image_end) - ABSOLUTE(__image_start) + 0x1fffff) / 0x200000;
/* The Linux setup header's sizes: the image's bytes in the file, in 16-byte units, and in memory. */
LINUX_SYSSIZE = (ABSOLUTE(__data_end) - ABSOLUTE(__image_start) + 15) / 16;
LINUX_INIT_SIZE = ABSOLUTE(__image_end) - ABSOLUTE(__image_start);
