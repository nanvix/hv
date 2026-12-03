/* hv's link layout: a static executable in the top 2 GiB of the address space, as the kernel code
   model expects. Each permission gets its own page-aligned PT_LOAD segment, and hvloader maps them
   at these addresses. */

ENTRY(_start)

PHDRS
{
    text PT_LOAD FLAGS(5);   /* R X */
    rodata PT_LOAD FLAGS(4); /* R */
    data PT_LOAD FLAGS(6);   /* R W */
}

SECTIONS
{
    . = 0xffffffff80000000;
    __hv_start = .;

    .text : { *(.text .text.*) } :text

    /* Each permission starts on a new page. The alignments are statements of their own, because the
       linker drops an output section without inputs, and its ALIGN() with it. */
    . = ALIGN(4K);
    __rodata_start = .;
    /* The table of hv's fault fixups ends the read-only data: pairs of the address of an
       instruction that may fault and the address where hv resumes if it does. */
    .rodata : {
        *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*)
        . = ALIGN(8);
        __hv_fixup_start = .;
        KEEP(*(.hv_fixup))
        __hv_fixup_end = .;
    } :rodata
    .got : { *(.got .got.*) } :rodata

    . = ALIGN(4K);
    __data_start = .;
    .data : { *(.data .data.*) } :data
    .bss : { *(.bss .bss.*) *(COMMON) } :data

    /* The bootstrap processor's stack, above a guard page that hv's page tables leave unmapped. */
    . = ALIGN(4K);
    __stack_guard = .;
    . += 4K;
    __boot_stack = .;
    .boot_stack (NOLOAD) : { *(.boot_stack) } :data

    /* The end of hv's image, on a page boundary: BootInfo must place at least this much. */
    . = ALIGN(4K);
    __hv_end = .;

    /DISCARD/ : { *(.eh_frame .eh_frame_hdr .note .note.*) }
}
