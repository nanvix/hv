/* Copyright(c) The Maintainers of Nanvix. */
/* Licensed under the MIT License. */

/* The x86_64-unknown-none probe: a static ELF that QEMU loads at 1 MiB. */
ENTRY(pvh_start)

SECTIONS
{
    . = 1M;
    .note.Xen : { *(.note.Xen) }
    .text : { *(.text.pvh) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data.pvh) *(.data .data.*) }
    .bss : { *(.bss.pvh) *(.bss .bss.*) }
}
