# Windows children

Plan: §9.4 `windows-child` (M7) and §8.3, with `hyperv-enlightenments`, `vlapic-hv`, `openvmm-virt-hv`, and
`svm-backend`.

A Windows Server 2025 child boots as the Azure Linux child does: through OpenVMM's UEFI firmware, from a disk on
VMBus, with a NIC on VMBus, in a partition that `hvctl` starts. It asks more of hv and of its VMM, though: a CPU
floor, more of Hyper-V's interface, MSRs that Linux leaves alone, frequent changes of its interrupt priority,
reboots, and an image that something must install. This page maps those needs against what hv and the OpenVMM fork
give a child today, names the gaps, and lays out how the image is made, where the child runs, and the order of the
work. It's a design: no Windows child has run under hv yet. The install and the boot under hv are v2 work: on
2026-12-18 the owner decided "Defer the Windows installation work to v2." (#2069).

## The child's machine

```mermaid
flowchart LR
    W["Windows Server 2025 child"]
    subgraph HV["hv"]
        POL["CPUID and MSR policies, CR8"]
        VL["vLAPIC (stage B)"]
    end
    subgraph ROOT["Root partition"]
        subgraph VMM["OpenVMM with virt_hv, one process per child"]
            FW["mu_msvm's UEFI firmware"]
            VB["VMBus: storvsp's disk and DVD,<br/>netvsp with consomme"]
            HV1["hv1: Hyper-V's interface"]
            APIC["User-mode APIC (stage A)"]
            COM["COM1: EMS and SAC"]
            GFX["synthvid with VNC,<br/>synthetic keyboard and mouse"]
        end
    end
    W -- "exits" --> HV
    HV -- "forwarded exits: port I/O, MMIO,<br/>other MSRs, hypercalls, HLT in stage A" --> VMM
    GFX -. "refused today: a device region" .-> HV
```

PLAN §9.4 names the devices. The fork's build in the root image, `openvmm-hv`, has every one of them, but not every
one runs under `virt_hv` yet:

| Device | OpenVMM's model | Under `virt_hv` today |
|---|---|---|
| Firmware | mu_msvm's UEFI, at the release that hv pins | Runs: the Azure Linux child boots through it |
| Disk | storvsp, VMBus's SCSI controller | Runs: the Linux children's disks |
| DVD | storvsp's DVD | Not run yet; only an install under hv would need it, which this design avoids |
| NIC | netvsp, with consomme (user-mode NAT) or a TAP device | consomme runs for the Linux children; TAP hasn't run |
| Video and input | synthvid, with a VNC server; the synthetic keyboard and mouse | Refused: synthvid's framebuffer is a device region, whose mapping changes while it's mapped, which `virt_hv` refuses ([OpenVMM on hv](openvmm.md#open-points)). The synthetic keyboard and mouse come only with the video, and take their input only from the VNC server, so they go with it |
| Console | A 16550 UART on COM1 | Runs: it's `hvctl`'s console |

Server 2025 installs without a TPM or Secure Boot, and the fork builds no vTPM; both come with Windows 11 children
(PLAN §9.5). So a Windows child runs headless at first, as hv's other children do. Its console is Windows' Emergency
Management Services (EMS) on COM1, with the Special Administration Console (SAC), and its NIC carries SSH.

## What Windows needs

**A CPU floor.** Server 2025 needs x86-64-v2 and PREFETCHW: CMPXCHG16B, LAHF and SAHF in 64-bit mode, POPCNT,
SSE4.2, PREFETCHW, and NX. Without them, it doesn't install. A child's CPUID offers each of them where the processor
has them ([setting up a child](openvmm.md#setting-up-a-child)), so the floor is the processor's, or QEMU's CPU
model's under nesting. Windows needs second-level translation and VT-x or AMD-V only for its Hyper-V role, which a
child doesn't run, since nested virtualization inside partitions is out of scope.

**Hyper-V's interface.** Windows uses what the hypervisor leaves offer. In step 1, hv forwards the whole interface to
OpenVMM's `hv1` ([enlightenments](enlightenments.md#step-1-forwarding)), which offers:
- the hypercall page, the VP index, the reference counter and TSC page, the frequencies, and the invariant-TSC
  control;
- the SynIC, with direct-mode synthetic timers;
- VMBus's two hypercalls. Without monitor pages, VMBus's channels are signaled with `HvSignalEvent`
  ([the Hyper-V interface](openvmm.md#the-hyper-v-interface)).

The hypervisor leaves recommend neither the flush and IPI hypercalls nor, in either stage, the synthetic APIC MSRs
and lazy EOI ([interrupts](openvmm.md#interrupts)). Windows does without what isn't offered, at a cost in speed, not
correctness. A call that Windows makes anyway fails with `HV_STATUS_INVALID_HYPERCALL_CODE`, which the inventory
looks for.

**MSRs.** hv completes the MSRs that a child's MSR policy covers, and forwards the rest to the VMM
([exit routing](exits-and-interrupts.md#exit-routing)). There, `virt_hv` answers the MSRs that Linux reads at boot,
the MTRRs and the machine-check MSRs among them; the user-mode APIC and `hv1` answer theirs; and every other MSR
gets #GP ([the run loop](openvmm.md#the-run-loop)). Windows may read MSRs beyond Linux's set, and may not survive
the #GP: OpenVMM's [issue #5162](https://github.com/microsoft/openvmm/issues/5162) shows a Windows guest, on another
backend, stopping at one MSR write that the VMM didn't know. Which MSRs Windows touches under hv is unknown until it
runs there; that's the inventory's first list.

**Its interrupt priority.** x64 Windows keeps its IRQL in CR8, so it reads or writes CR8 at each IRQL change, as
every spin lock does. hv intercepts a child's CR8 both ways, in both stages, since it keeps the child's task
priority itself ([interrupts](openvmm.md#interrupts), [vLAPIC](vlapic.md#running-a-stage-b-vp)). So each access is
an exit to hv, though not to the VMM. VMX's TPR shadow or SVM's virtual TPR would spare most of them; hv's design
leaves both out for now.

**The APIC and timers.**
- **Stage A,** today: EOIs and the x2APIC MSRs exit to the VMM, each a round trip to the root
  ([interrupts](openvmm.md#interrupts)). Stage B moves them into hv's vLAPIC ([vLAPIC](vlapic.md)).
- **x2APIC:** a UEFI child's APIC starts in x2APIC mode ([hvctl](../hvctl.md#the-vmms-command-lines)), which
  Windows supports. Stage B serves x2APIC mode, and in xAPIC mode only the aligned 4-byte MOVs to the xAPIC page,
  whose other accesses go to the VMM ([the assists](vlapic.md#the-assists-in-order)).
- **The APIC timer:** stage A's has no TSC-deadline mode. Stage B's has all three modes, but OpenVMM doesn't set the
  frequency of the one-shot and periodic ones yet ([#2803](https://github.com/nanvix/hv/issues/2803)): in either, a
  stage B child gets no timer interrupts. Which timer Windows takes, the synthetic timers or the APIC's, decides whether
  it needs them. Until someone has run it there, `windows-server`'s manifest asks for stage A
  (`--hypervisor hv:stage=a`, [#2052](https://github.com/nanvix/hv/issues/2052)).
- **Halts:** in stage A, each halt of an idle VP is a round trip to the VMM ([performance](../perf.md#known-costs));
  in stage B, the VP waits in `hvdrv`.

**Reboots.** Windows reboots after updates and some configuration changes. A partition's VMM exits when its child
resets, and the partition's service fails ([partitions as services](root-software.md#partitions-as-services)). So
`hvctl` restarts a partition whose manifest says `on_reset = "restart"`, up to 5 times an hour by default (decided
2026-12-06; [hvctl](../hvctl.md)), each time as a new partition, and `hvctl console` follows it across the restarts.
`virt_hv` doesn't reset a child in place, which would also have to reset what hv keeps for a stage B partition.
Without OpenVMM's VMGS file, the firmware's variables don't persist across restarts, and the firmware boots the
disk's default loader, which Setup installs too.

### The gaps, against M7 today

| Need | Today | Gap | Settled by |
|---|---|---|---|
| The CPU floor | Offered where the processor has it | None | — |
| Disk and NIC on VMBus | They run for Linux children | None known; Windows' drivers to check | `windows-child` |
| Video and input | `virt_hv` refuses device regions | Unmapping on change, or an `hvdrv` that follows the VMM's mappings | The owner, then `openvmm-virt-hv` |
| Hyper-V's interface | Step 1: forwarded to `hv1` | None to boot; step 2's fast paths, for speed. Fast path 0, the hypercall page, needs the fork's fix of issue #1915 before a child opts in, since Windows writes the hypercall MSR at boot | `hyperv-enlightenments` |
| MSRs outside the policy | #GP, unless the VMM handles them | Unknown: the inventory's list | `windows-child`, with `openvmm-virt-hv` for the VMM's answers |
| CR8 | An exit to hv per access | A TPR shadow or virtual TPR | `vlapic-hv` |
| The APIC timer | Stage B: TSC-deadline mode; the clock of the other two stands still | Their frequency, from OpenVMM, if Windows uses the APIC timer | `vlapic-hv` |
| Reboots | The partition's service fails | `hvctl` restarts the partition, where its manifest says `on_reset = "restart"`, up to 5 times an hour (decided 2026-12-06) | `hvdrv-module` (#1952) |
| Children under SVM | After the root's run under SVM, in `svm-backend`'s order | A child's VP over SVM | `svm-backend` |

## Making the image

PLAN §8.3 has the owner supply the evaluation ISO, and suggests installing it in a local Hyper-V Gen2 VM, whose disk
boots under OpenVMM, since both use mu_msvm and the same VMBus devices. A Hyper-V VM needs Hyper-V's management tools
and a member of the Administrators or Hyper-V Administrators group to run them, though, which the fleet's agents
aren't. **Adopted instead** (provisionally, 2026-12-06, with the Hyper-V VM as the owner's manual fallback): an
unattended install with OpenVMM itself, on a Windows development host's Windows Hypervisor Platform (WHP), as a
standard user. [Windows images](../windows-images.md) has the procedure.

```mermaid
flowchart LR
    ISO[("The evaluation ISO:<br/>hash-pinned, never committed")]
    ANS[("An answer-file ISO,<br/>built from the repository")]
    subgraph HOST["Windows development host, as a standard user"]
        SETUP["OpenVMM on WHP: mu_msvm,<br/>two DVDs and a fixed VHD on storvsp,<br/>consomme, COM1"]
    end
    VHD[("The installed disk:<br/>a fixed VHD")]
    subgraph RUN["hv under QEMU"]
        ROOT["The root's second NVMe disk,<br/>whose writes QEMU discards"]
        CHILD["The child, from its manifest's disk"]
    end
    ISO --> SETUP
    ANS --> SETUP
    SETUP -- "the last logon command shuts down,<br/>and OpenVMM exits" --> VHD
    VHD --> ROOT --> CHILD
```

- **The same machine.** The install runs a Windows build of OpenVMM, at the fork's pin where it builds there, with
  mu_msvm at hv's pinned release: the device models and firmware that the child gets under hv. So the installed disk
  needs no conversion and no new drivers.
- **One disk format for both VMMs.** OpenVMM creates the disk as a fixed VHD, which its user-mode parser reads on
  Windows and on Linux. QEMU attaches the same file to the root, as `child-azurelinux` attaches its child's disk, so
  a run's writes are discarded and the image stays as installed.
- **Unattended.** Setup reads an answer file from the root of any removable medium, so a second, small ISO carries
  it, which Windows' own image-mastering API builds, without the ADK or administrator rights. The answer file
  partitions the disk for UEFI, installs Server Core, sets the administrator's password from a local secret, turns
  on EMS on COM1, enables OpenSSH's server, and ends with a shutdown. OpenVMM makes the guest's shutdown its own
  exit, and resets the guest in place, so Setup's reboots stay inside one run, and the run's end is the install's.
- **Headless.** The firmware's console is COM1, which takes input too. The DVD's boot loader asks for a key before it
  boots, so the install's driver answers it over the serial port, on the first boot only. Setup's screens go unseen;
  an install that fails runs again with OpenVMM's video and VNC, which WHP allows.
- **A rehearsal before hv.** The image boots on WHP with OpenVMM's own APIC and Hyper-V emulator in place of the
  hypervisor's (`--hypervisor whp:user_mode_apic,no_enlightenments`): much of the VMM's side of stage A under hv.
  That shows, at WHP's speed, what Windows asks of `hv1` and of the user-mode APIC. It can't show the MSRs, which
  WHP's hypervisor answers itself, nor Windows' timekeeping under hv: in that mode, OpenVMM offers neither the
  frequency MSRs nor the invariant-TSC control that `virt_hv` offers, and its reference clock doesn't follow the
  TSC, so Windows may pick other clocks and timers there. Its findings count where the two offers match.
- **Activation.** The evaluation runs for 180 days, and must be activated online, through consomme's NAT, soon after
  it's installed, which the install does. The image keeps automatic updates off, and is rebuilt before it expires.

**Checked** (2026-12-06, on a Windows 11 host with WHP, as a standard user): OpenVMM's CI build ran mu_msvm, at hv's
pinned release, headless with its console on COM1, both on WHP's own Hyper-V interface and APIC and on OpenVMM's,
the rehearsal's mode. The firmware negotiated VMBus, opened storvsp, with a fixed VHD that OpenVMM created and, as a
DVD, an ISO that Windows' image-mastering API built, and opened netvsp, with consomme. With nothing to boot, it shut
down, and OpenVMM exited. QEMU reads the same VHD. **Not checked yet,** and deferred to v2 with the install (#2069):
Setup itself, which needs the ISO; the answer to the DVD's prompt over COM1; and EMS on the installed system.

## Where it runs

`windows-server` runs where hv runs children, outside CI ([nesting levels](build-and-test.md#nesting-levels)):
- **The AMD development host,** under nested SVM, once children run under SVM, which follows the root's run under SVM
  in `svm-backend`'s order ([order and owners](svm-backend.md#order-and-owners)). The child runs at L2, beside the
  root, with hv at L1 in a QEMU/WHPX VM.
- **Intel hardware, later:** the bare-metal test machine, whose runs are deferred to v2 with all physical validation
  (#2053), or an Intel development host.
- **Not in CI, for now:** QEMU's TCG can't run hv's children, since it lacks XSAVEC and XSAVES. The KVM lane
  ([CI](../ci.md#the-kvm-lane)) nests hv a level deeper, on hosted Intel runners, and runs Linux children there. A
  Windows child exits far more often, so whether it fits the lane's time is doubtful until measured runs say so.

**The cost of nesting.** Every exit of an L2 child goes to the L0 hypervisor first, which hands it to hv. An exit
for the VMM then enters the root and comes back, each step through L0 again. SVM's control block is memory, so hv's
own accesses to it don't trap, as nested VMX's do without VMCS shadowing, but the transitions remain. Windows exits
more often than Linux: at each IRQL change, at each EOI and timer interrupt in stage A, and at each idle halt. So
its boots will be long, and `windows-server`'s timeouts come from measured runs. What helps, in order: making the
image outside hv (above), Server Core, stage B, which keeps EOIs and timers in hv, and, later, step 2's fast paths
and a virtual TPR.

## The order

Steps 1 to 5 are v2 work, since the owner deferred the install and, with it, the boot under hv (2026-12-18, #2069).

0. **Design and inventory:** this page.
1. **The image:** the owner's ISO; the answer file and the install's driver; the image's pins, and where it's kept.
   Done when an unattended run on WHP makes a disk that boots to SAC on COM1.
2. **The rehearsal:** the image on WHP with OpenVMM's own APIC and Hyper-V emulator, and a list of the hypercalls
   and synthetic MSRs that Windows uses where the two offers match, against `virt_hv`'s offer.
3. **The gaps that block a boot:** whatever the rehearsal finds missing in `hv1`'s offer.
4. **Under hv,** once children run under SVM, on the AMD development host: stage A, then stage B; the clocks and
   timers that Windows takes there; the MSRs from the VMM's warnings, and their fixes; and the `windows-server`
   scenario, in which the root starts the child from a manifest, waits for SAC on COM1, then checks the disk and the
   NIC over SSH, through consomme's port forwarding.
5. **Mixed Linux and Windows children,** and `windows-server` every night, on the AMD host first and on Intel
   hardware once there's one (PLAN §9.4's "Done when").

## Design rationale

- **The image outside hv:** Setup is the child's longest and busiest run, which nesting would slow the most. WHP
  runs it at near-native speed, with the same devices, so hv only ever boots an installed system.
- **OpenVMM rather than a Hyper-V VM:** it needs no administrator rights, it's scriptable from end to end, and it's
  the VMM and firmware that the child gets under hv, rather than Hyper-V's own, which they only resemble.
- **A fixed VHD:** one file that both OpenVMM's and QEMU's parsers read, with nothing to convert.
- **Headless, with EMS and SAC on COM1:** the serial port is what hv's scenarios read, and it needs no device region.
- **Server Core:** a smaller install, with fewer services at boot, and so fewer exits; Desktop Experience waits for
  video.

## Open points

- Device regions, for video and input: deferred, since Windows children run headless (2026-12-06)
  ([OpenVMM on hv](openvmm.md#open-points); the owner, then `openvmm-virt-hv`).
- The MSRs that Windows needs beyond a child's policy, in the VMM or in the policy (`windows-child`, with
  `openvmm-virt-hv` for the VMM's answers).
- A virtual TPR for CR8, and OpenVMM's frequency for the APIC timer's one-shot and periodic modes, if Windows uses them
  (`vlapic-hv`).
- The TLFS's guest crash MSRs: `virt_hv` neither offers nor handles them, so Windows doesn't write them, and a
  bugcheck's code shows only on EMS. Offering them, as OpenVMM's WHP and KVM backends do, would put it in the VMM's
  log (`openvmm-virt-hv`).

Related: [OpenVMM on hv](openvmm.md), [Hyper-V enlightenments](enlightenments.md), [vLAPIC](vlapic.md),
[root-side software](root-software.md), [build and test](build-and-test.md), [SVM backend](svm-backend.md),
[hvctl](../hvctl.md).
