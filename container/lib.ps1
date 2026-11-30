# Shared settings and helpers for setup.ps1, start.ps1 and stop.ps1 (Windows).
# Keep in sync with container/lib.sh.

$ErrorActionPreference = 'Stop'

$RepoDir = Split-Path -Parent $PSScriptRoot

# Names can be overridden, e.g. to run environments for two clones side by side.
$DevenvName = if ($env:DEVENV_NAME) { $env:DEVENV_NAME } else { 'asi-dev' }
$Image = "localhost/${DevenvName}:latest"
$LakeVolume = "$DevenvName-lake"
$HomeVolume = "$DevenvName-home"
$ApiKeySecret = if ($env:DEVENV_API_KEY_SECRET) { $env:DEVENV_API_KEY_SECRET } else { 'uni-potsdam-api-key' }
$ApiUrl = 'https://llm.ki.k8s.rz.uni-potsdam.de/v1'

# Host ports; they are always bound to localhost only.
$OpencodePort = if ($env:DEVENV_OPENCODE_PORT) { $env:DEVENV_OPENCODE_PORT } else { '4096' }
$BlueprintPort = if ($env:DEVENV_BLUEPRINT_PORT) { $env:DEVENV_BLUEPRINT_PORT } else { '8000' }
$HomepagePort = if ($env:DEVENV_HOMEPAGE_PORT) { $env:DEVENV_HOMEPAGE_PORT } else { '4000' }

function Write-Info([string]$Message) { Write-Host "==> $Message" -ForegroundColor Blue }
function Write-Warn([string]$Message) { Write-Host "Warning: $Message" -ForegroundColor Yellow }
function Stop-WithError([string]$Message) {
    Write-Host "Error: $Message" -ForegroundColor Red
    exit 1
}

# Runs podman and fails on a non-zero exit code.
function Invoke-Podman {
    & podman @args
    if ($LASTEXITCODE -ne 0) { Stop-WithError "The command 'podman $($args -join ' ')' failed." }
}

function Assert-Podman {
    if (-not (Get-Command podman -ErrorAction SilentlyContinue)) {
        Stop-WithError "Podman is not installed. See CONTRIBUTING.md, section 'Prerequisites'."
    }
    & podman info *> $null
    if ($LASTEXITCODE -ne 0) {
        Stop-WithError "Podman is installed but not working. Run 'podman machine start' (or start it in Podman Desktop) first."
    }
    $rootless = & podman info --format '{{.Host.Security.Rootless}}' 2>$null
    if ($rootless -ne 'true') {
        Stop-WithError "The Podman machine must run rootless. Run 'podman machine set --rootful=false' and restart it."
    }
}

function Test-ContainerExists {
    & podman container exists $DevenvName
    return ($LASTEXITCODE -eq 0)
}

function Test-ContainerRunning {
    $state = & podman container inspect --format '{{.State.Running}}' $DevenvName 2>$null
    return ($state -eq 'true')
}

function Test-SecretExists {
    & podman secret inspect $ApiKeySecret *> $null
    return ($LASTEXITCODE -eq 0)
}

function New-DevContainer {
    $gitEnv = @()
    $gitName = (& git -C $RepoDir config user.name 2>$null)
    $gitEmail = (& git -C $RepoDir config user.email 2>$null)
    if ($gitName) { $gitEnv += @('-e', "GIT_AUTHOR_NAME=$gitName", '-e', "GIT_COMMITTER_NAME=$gitName") }
    if ($gitEmail) { $gitEnv += @('-e', "GIT_AUTHOR_EMAIL=$gitEmail", '-e', "GIT_COMMITTER_EMAIL=$gitEmail") }

    Invoke-Podman create `
        --name $DevenvName `
        --hostname $DevenvName `
        --init `
        --userns 'keep-id:uid=1000,gid=1000' `
        --publish "127.0.0.1:${OpencodePort}:4096" `
        --publish "127.0.0.1:${BlueprintPort}:8000" `
        --publish "127.0.0.1:${HomepagePort}:4000" `
        --volume "${RepoDir}:/workspace" `
        --volume "${LakeVolume}:/workspace/.lake" `
        --volume "${HomeVolume}:/home/lean" `
        --secret "${ApiKeySecret},type=mount,target=uni-potsdam-api-key,uid=1000,gid=1000,mode=0400" `
        @gitEnv `
        $Image | Out-Null
}

function Wait-DevContainer {
    for ($i = 0; $i -lt 30; $i++) {
        & podman exec $DevenvName test -s /home/lean/.config/devenv/opencode-web-password 2>$null
        if ($LASTEXITCODE -eq 0) { return }
        Start-Sleep -Seconds 1
    }
    Write-Warn 'The container is slow to start; continuing anyway.'
}

function Show-AccessInfo {
    $password = & podman exec $DevenvName cat /home/lean/.config/devenv/opencode-web-password 2>$null
    if (-not $password) { $password = '<not available yet; run .\start.ps1 again>' }
    Write-Host ''
    Write-Host "  OpenCode in the browser:  http://localhost:$OpencodePort"
    Write-Host '      user name: opencode'
    Write-Host "      password:  $password"
    Write-Host "  Blueprint (after running serve-blueprint):  http://localhost:$BlueprintPort"
    Write-Host "  Home page (after running serve-homepage):   http://localhost:$HomepagePort"
    Write-Host ''
}
