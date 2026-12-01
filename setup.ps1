# One-time setup of the development environment on Windows; run it again to update.
#
#   .\setup.ps1          build the image, create the container, fetch Mathlib, build the project
#   .\setup.ps1 -ApiKey  additionally replace the stored University of Potsdam API key
param([switch]$ApiKey)

. (Join-Path $PSScriptRoot 'container\lib.ps1')

function Read-ApiKey {
    Write-Host 'Please enter your University of Potsdam API key.'
    Write-Host '(The input is hidden. It is stored as a Podman secret, never in the repository.)'
    $secure = Read-Host -AsSecureString 'API key'
    $bstr = [Runtime.InteropServices.Marshal]::SecureStringToBSTR($secure)
    try { $key = [Runtime.InteropServices.Marshal]::PtrToStringBSTR($bstr) }
    finally { [Runtime.InteropServices.Marshal]::ZeroFreeBSTR($bstr) }
    if (-not $key) { Stop-WithError 'No API key entered.' }

    $status = 0
    try {
        $response = Invoke-WebRequest -Uri "$ApiUrl/models" -Headers @{ Authorization = "Bearer $key" } `
            -UseBasicParsing -TimeoutSec 15
        $status = [int]$response.StatusCode
    } catch {
        if ($_.Exception.Response) { $status = [int]$_.Exception.Response.StatusCode }
    }
    if ($status -eq 200) {
        Write-Info 'The API key works.'
    } elseif ($status -eq 401 -or $status -eq 403) {
        Stop-WithError 'The university API rejected this key. Please check it and run .\setup.ps1 -ApiKey again.'
    } else {
        Write-Warn "Could not reach the university API (HTTP status '$status'). Are you on the university network or VPN? The key is stored anyway."
    }

    if (Test-SecretExists) { Invoke-Podman secret rm $ApiKeySecret | Out-Null }
    # Write the key without a trailing newline to a short-lived file that only this user can read.
    $tmp = New-TemporaryFile
    try {
        [IO.File]::WriteAllText($tmp.FullName, $key)
        Invoke-Podman secret create $ApiKeySecret $tmp.FullName | Out-Null
    } finally {
        Remove-Item -Force $tmp.FullName
    }
    Write-Info "API key stored as Podman secret '$ApiKeySecret'."
}

Assert-Podman
Set-Location $RepoDir

# The container must be removed before its secret can be replaced; it is
# recreated below. Volumes (Lean caches, OpenCode data) are kept.
if (Test-ContainerExists) {
    Write-Info 'Removing the old container (your files and caches are kept).'
    Invoke-Podman rm --force --time 20 $DevenvName | Out-Null
}

if ($ApiKey -or -not (Test-SecretExists)) { Read-ApiKey }

Write-Info 'Building the container image (the first time this takes a while).'
Invoke-Podman build --pull=newer --tag $Image --file container/Containerfile .

Write-Info 'Creating the container.'
New-DevContainer
Invoke-Podman start $DevenvName | Out-Null
Wait-DevContainer

Write-Info 'Downloading the prebuilt Mathlib cache and building the project.'
Invoke-Podman exec --workdir /workspace $DevenvName bash -lc 'lake exe cache get && lake build'

Write-Info 'Setup complete. Start working with: .\start.ps1'
Show-AccessInfo
