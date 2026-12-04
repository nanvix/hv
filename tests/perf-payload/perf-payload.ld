/* Copyright(c) The Maintainers of Nanvix. */
/* Licensed under the MIT License. */

/*
 * The payload's link layout, as child-payload's: hv-testvmm copies its flat image to 1 MiB, in
 * identity-mapped memory that it zeroed, and starts it at its first byte. So the entry comes first,
 * and the image ends with .bss, which the flat image leaves out.
 */
ENTRY(_start)

SECTIONS
{
    . = 0x100000;
    .text : { KEEP(*(.text.entry)) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data .data.*) }
    .bss : { *(.bss .bss.*) *(COMMON) }
    /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}

ASSERT(_start == 0x100000, "the entry must be the image's first byte")
