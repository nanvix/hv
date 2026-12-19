# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The Windows Server 2025 image's first-logon steps (docs/windows-images.md). The answer file
# (autounattend.xml) runs this script from the answer-file ISO at the install's only automatic logon, as
# Administrator. Windows starts every first-logon command at once, so the steps run here, in order, and the
# shutdown that ends the install's OpenVMM run comes last. The steps' output goes to C:\hv\.

$ErrorActionPreference = 'Continue'
New-Item -ItemType Directory -Force -Path C:\hv | Out-Null
Start-Transcript -Path C:\hv\first-logon.txt -Append | Out-Null

# The steps that the image needs. One that fails is logged, and named on COM2 in place of the line that says that the
# install is done, so that the driver refuses the image.
$failed = [Collections.Generic.List[string]]::new()
function Invoke-Step([string] $Name, [scriptblock] $Body) {
    $ErrorActionPreference = 'Stop'
    try {
        $global:LASTEXITCODE = 0
        & $Body
        if ($global:LASTEXITCODE -ne 0) {
            throw "it exited with $global:LASTEXITCODE"
        }
    } catch {
        Write-Output "FAILED: ${Name}: $_"
        $failed.Add($Name)
    }
}

# OpenSSH's server, which Server 2025 installs but doesn't start, with its firewall rule.
Invoke-Step 'sshd' {
    Set-Service -Name sshd -StartupType Automatic
    Start-Service -Name sshd
    if (Get-NetFirewallRule -Name OpenSSH-Server-In-TCP -ErrorAction SilentlyContinue) {
        Enable-NetFirewallRule -Name OpenSSH-Server-In-TCP
    } else {
        New-NetFirewallRule -Name OpenSSH-Server-In-TCP -DisplayName 'OpenSSH Server' -Direction Inbound `
            -Protocol TCP -LocalPort 22 -Action Allow | Out-Null
    }
}

# No automatic updates, which reboot and change the image.
Invoke-Step 'updates' {
    & reg.exe add 'HKLM\SOFTWARE\Policies\Microsoft\Windows\WindowsUpdate\AU' /v NoAutoUpdate /t REG_DWORD /d 1 /f
}

# The evaluation's online activation, through the NAT of the install's VMM. It's tried, and its output kept: an
# evaluation runs before its activation too.
& cscript.exe //nologo "$env:WINDIR\System32\slmgr.vbs" /ato *> C:\hv\activation.txt

# No copy of the password in the image, and no further automatic logon: Windows adds one to the answer file's
# LogonCount, so the count goes to 0, as Microsoft's documented workaround has it. Setup's cached copies of the
# answer file go too.
$winlogon = 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Winlogon'
Invoke-Step 'autologon' {
    Set-ItemProperty -Path $winlogon -Name AutoLogonCount -Type DWord -Value 0
    Set-ItemProperty -Path $winlogon -Name AutoAdminLogon -Type String -Value '0'
    Remove-ItemProperty -Path $winlogon -Name DefaultPassword -ErrorAction SilentlyContinue
    if (Get-ItemProperty -Path $winlogon -Name DefaultPassword -ErrorAction SilentlyContinue) {
        throw 'the stored password is still there'
    }
}
Remove-Item -Force -ErrorAction SilentlyContinue "$env:WINDIR\Panther\unattend.xml", "$env:WINDIR\Panther\Unattend\unattend.xml"

Stop-Transcript | Out-Null
# The install's driver (tools\new-windows-image.ps1) reads this line on COM2, since EMS holds COM1.
$line = if ($failed.Count) { "hv-image: failed: $($failed -join ', ')" } else { 'hv-image: installed' }
try {
    $com2 = [IO.Ports.SerialPort]::new('COM2', 115200)
    $com2.Open()
    $com2.WriteLine($line)
    $com2.Close()
} catch {
    Add-Content -Path C:\hv\first-logon.txt -Value "COM2: $($_.Exception.Message)"
}
& shutdown.exe /s /t 0 /c 'hv: the image is installed'
