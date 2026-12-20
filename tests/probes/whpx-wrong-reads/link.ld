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
    .text : { *(.text.boot) *(.text .text.*) }
    . = ALIGN(4096);
    __text_end = .;
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data.boot) *(.data .data.*) }
    .bss : { *(.bss .bss.*) *(COMMON) }
}
