[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Encounter,
    [Parameter(Mandatory)][string]$Stage,
    [string]$ProofRuntime,
    [string]$Shared,
    [string]$Lean,
    [string]$Candidate = (Split-Path -Parent $PSScriptRoot),
    [ValidateSet('seal', 'check-seal', 'check-site', 'check-theory', 'check-proofs', 'check-parity', 'check', 'release')][string]$Mode = 'release'
)

$ErrorActionPreference = 'Stop'
$project = Split-Path -Parent $PSScriptRoot
$Encounter = (Resolve-Path -LiteralPath $Encounter).ProviderPath
$Candidate = (Resolve-Path -LiteralPath $Candidate).ProviderPath
$Stage = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Stage)
$candidatePrefix = $Candidate.TrimEnd('\', '/') + [IO.Path]::DirectorySeparatorChar
if (Test-Path -LiteralPath $Stage) { throw 'Choose a fresh stage directory.' }
if ($Stage.StartsWith($candidatePrefix, [StringComparison]::OrdinalIgnoreCase)) {
    throw 'The stage must be outside the candidate.'
}

function Invoke-Encounter([string]$Root, [string]$Declaration, [string[]]$Arguments) {
    & $Encounter run --declaration $Root $Declaration @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Encounter refused $Declaration ($LASTEXITCODE)." }
}

function Invoke-Lean([string[]]$Arguments) {
    $output = & $Lean @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Lean failed for $Arguments ($LASTEXITCODE). $output" }
    return $output
}

function Write-Lines([string]$Path, [string[]]$Lines) {
    [IO.File]::WriteAllText($Path, ($Lines -join [char]10) + [char]10)
}

# Reject links before copying, so the package checked is the package selected.
$entries = Get-ChildItem -LiteralPath $Candidate -Force | Where-Object Name -ne '.git'
foreach ($entry in $entries) {
    if (($entry.Attributes -band [IO.FileAttributes]::ReparsePoint) -or
        ($entry.PSIsContainer -and (Get-ChildItem -LiteralPath $entry.FullName -Force -Recurse -Attributes ReparsePoint | Select-Object -First 1))) {
        throw "The local release stage does not accept linked entries: $($entry.FullName)"
    }
}

$snapshot = Join-Path $Stage 'candidate'
$verifier = Join-Path $Stage 'encounter'
New-Item -ItemType Directory -Path $snapshot, $verifier | Out-Null
foreach ($entry in $entries) { Copy-Item -LiteralPath $entry.FullName -Destination $snapshot -Recurse }
Copy-Item -LiteralPath (Join-Path $project 'encounter/release') -Destination $verifier -Recurse
$declaration = 'encounter/release/verify.rel'
$policy = Join-Path $verifier 'release/policy.rel'

function Invoke-SiteChecks {
    if (!$Shared) { throw 'Specify the shared renderer directory.' }
    $renderer = (Resolve-Path -LiteralPath $Shared).ProviderPath
    foreach ($step in 'pages', 'guide', 'verify') {
        Invoke-Encounter $Stage 'encounter/release/site-check.rel' @($step)
    }
    $catalogue = Join-Path $Stage 'catalogue'
    New-Item -ItemType Directory -Path $catalogue | Out-Null
    Get-ChildItem -LiteralPath $snapshot -Force | ForEach-Object {
        Copy-Item -LiteralPath $_.FullName -Destination $catalogue -Recurse
    }
    $builders = Select-String -LiteralPath $policy -Pattern '^\("release", "catalogueBuilder", "([^"]+)"\)$' |
        ForEach-Object { $_.Matches[0].Groups[1].Value }
    foreach ($builder in $builders) {
        Copy-Item -LiteralPath (Join-Path $project $builder) -Destination (Join-Path $catalogue $builder) -Force
    }
    Copy-Item -LiteralPath $renderer -Destination (Join-Path $catalogue 'shared') -Recurse
    Invoke-Encounter $catalogue 'encounter/site/catalogue.rel' @()
}

if ($Mode -in 'seal', 'check-seal') {
    Invoke-Encounter $Stage $declaration @($Mode)
    return
}

Invoke-Encounter $Stage $declaration @('check-seal')
if ($Mode -eq 'check-site') {
    Invoke-SiteChecks
    Invoke-Encounter $Stage $declaration @($Mode)
    return
}
$replay = 'encounter/release/theory-replay.rel'
Invoke-Encounter $Stage $replay @('run-1')
Invoke-Encounter $Stage $replay @('run-2')
if ($Mode -eq 'check-theory') {
    Invoke-Encounter $Stage $declaration @($Mode)
    return
}

if (!$ProofRuntime) { $ProofRuntime = $Encounter }
$ProofRuntime = (Resolve-Path -LiteralPath $ProofRuntime).ProviderPath
Invoke-Encounter $Stage 'encounter/release/proof-prepare.rel' @()
$nativeProof = Join-Path $Stage 'native-proof'
$admission = & $ProofRuntime test --declaration $nativeProof application.rel
if ($LASTEXITCODE -ne 0) {
    throw "Native module admission failed ($LASTEXITCODE). Use a native Encounter executable with the /2 frontend for -ProofRuntime."
}
Write-Lines (Join-Path $nativeProof 'linker.txt') $admission
$groups = & $ProofRuntime run --declaration $nativeProof application.rel
if ($LASTEXITCODE -ne 0) { throw "Native Encounter proof.all failed ($LASTEXITCODE)." }
Write-Lines (Join-Path $nativeProof 'proofs.rel') $groups
if ($Mode -eq 'check-proofs') {
    Invoke-Encounter $Stage $declaration @($Mode)
    return
}

if (!$Lean) { throw 'Specify the independent Lean executable.' }
$Lean = (Resolve-Path -LiteralPath $Lean).ProviderPath
if ($Mode -ne 'check-parity') {
    Invoke-SiteChecks
}

$proofs = Join-Path $Stage 'lean-check'
$leanParity = Join-Path $proofs 'parity'
$encounterParity = Join-Path $nativeProof 'parity'
New-Item -ItemType Directory -Path $proofs, $leanParity, $encounterParity | Out-Null
$matrices = Select-String -LiteralPath (Join-Path $verifier 'release/parity-matrices.rel') -Pattern '^\("([A-Za-z]+Parity)", "rows", "[0-9]+"\)$' |
    ForEach-Object { $_.Matches[0].Groups[1].Value }
$modules = Select-String -LiteralPath $policy -Pattern '^\("lean", "module", "([A-Za-z]+)"\)$' |
    ForEach-Object { $_.Matches[0].Groups[1].Value }
$previousLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $snapshot
try {
    Write-Lines (Join-Path $proofs 'version.txt') (Invoke-Lean @('--version'))
    $libdir = Invoke-Lean @('--print-libdir')
    $env:LEAN_PATH = $proofs + [IO.Path]::PathSeparator + $libdir
    foreach ($module in $modules) {
        Invoke-Lean @('--root=lean', '-o', (Join-Path $proofs "$module.olean"), "lean/$module.lean")
    }
    Write-Lines (Join-Path $proofs 'audit.txt') (Invoke-Lean @('--root=lean', 'lean/Audit.lean'))
    foreach ($matrix in $matrices) {
        Write-Lines (Join-Path $leanParity "$matrix.txt") (Invoke-Lean @('--root=lean', '--run', "lean/$matrix.lean"))
    }
} finally {
    Pop-Location
    $env:LEAN_PATH = $previousLeanPath
}

foreach ($matrix in $matrices) {
    $rows = & $ProofRuntime run --declaration $nativeProof application.rel $matrix
    if ($LASTEXITCODE -ne 0) { throw "Native Encounter failed $matrix ($LASTEXITCODE)." }
    Write-Lines (Join-Path $encounterParity "$matrix.txt") $rows
}

try {
    Invoke-Encounter $Stage $declaration @($Mode)
} catch {
    $report = Join-Path $Stage 'generated/verification.txt'
    if (Test-Path -LiteralPath $report) { Get-Content -LiteralPath $report }
    throw
}
