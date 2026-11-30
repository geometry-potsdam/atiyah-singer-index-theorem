# Start (or resume) the development environment on Windows and open a shell inside it.
# Run it again in another terminal window to open a second shell.

. (Join-Path $PSScriptRoot 'container\lib.ps1')

Assert-Podman
if (-not (Test-ContainerExists)) {
    Stop-WithError 'The development environment has not been set up yet. Run .\setup.ps1 first.'
}

if (-not (Test-ContainerRunning)) {
    Write-Info 'Starting the development environment.'
    Invoke-Podman start $DevenvName | Out-Null
    Wait-DevContainer
}

Show-AccessInfo
& podman exec --interactive --tty --env TERM=xterm-256color --workdir /workspace $DevenvName bash --login
