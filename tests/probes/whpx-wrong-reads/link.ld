/* Copyright(c) The Maintainers of Nanvix. */
/* Licensed under the MIT License. */

/* A static ELF that QEMU's -kernel loads at 1 MiB. The probe checks the text between __text_start
   and __text_end, whose pages hold nothing else. */
ENTRY(pvh_start)

SECTIONS
{
    . = 1M;
    .note.Xen : { *(.note.Xen) }
    . = ALIGN(4096);
    __text_start = .;
    .text : { *(.text.boot) __boot_end = .; *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data.boot) *(.data .data.*) }
    .bss : { *(.bss .bss.*) *(COMMON) }
}

/* The exceptions' entry, in .text.boot, waits for the text past this page alone (src/idt.rs). */
ASSERT(__boot_end <= __text_start + 4096, "the text's first page can't hold .text.boot")
