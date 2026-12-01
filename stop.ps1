# Stop the development environment on Windows. Nothing is deleted: your files,
# Lean caches and OpenCode history are kept and .\start.ps1 resumes where you left off.

. (Join-Path $PSScriptRoot 'container\lib.ps1')

Assert-Podman
if ((Test-ContainerExists) -and (Test-ContainerRunning)) {
    Write-Info 'Stopping the development environment.'
    Invoke-Podman stop --time 20 $DevenvName | Out-Null
}
Write-Info 'Stopped. Your work is saved; run .\start.ps1 to continue.'
