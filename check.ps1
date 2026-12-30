# Rebuild from sources with the local Windows Lean/Mathlib cache.
# On other machines use Lake as described in README.md.
param([string]$ToolsRoot = (Join-Path (Split-Path $PSScriptRoot -Parent) '.lean-tools'))
$ErrorActionPreference = 'Stop'
$leanExe = Join-Path $ToolsRoot 'lean-4.19.0-windows\bin\lean.exe'
$math = Join-Path $ToolsRoot 'mathlib'
$libs = Join-Path $math '.lake\build\lib\lean'
if (!(Test-Path -LiteralPath $leanExe) -or !(Test-Path -LiteralPath $libs)) {
  throw "Missing local Lean or Mathlib cache. See README.md for Lake instructions."
}
$modules = @('Statement','Crossing','Family','General','Negative','Cubic','Small','Large',
  'Graph','Stationary','Reduction','Threshold','Sharp','Branch','Envelope','Realization',
  'Compact','Euler','Signs','Variation','Uniqueness','Ratio','Interval','TwoValues',
  'Counts','Direction','Equal','Group','Remaining',
  'Secant','Roots','Curvature','Perturb','AllGroups','Profiles','Mode','Ray','Level','OptimalBranch','Compare','Peak','Initial','Tail','Later','Bend','UniqueBranch','MaxDerivative','ArgLimit','Partial','EnvelopeDerivative','Active','Positive','Mass','HighSlope','SmallIntercept','LogGain','Denominator','Slope','Complete','Conjecture')
$oldPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
  $log = Join-Path $PSScriptRoot 'verification.txt'
  $fresh = Join-Path $PSScriptRoot ('.lake\verified-' + [Guid]::NewGuid().ToString('N'))
  New-Item -ItemType Directory -Path (Join-Path $fresh 'StarProof') -Force | Out-Null
  $deps = Get-ChildItem -Directory (Join-Path $math '.lake\packages') |
    ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
  $env:LEAN_PATH = (@($fresh, $libs) + $deps) -join ';'
  $env:LEAN_NUM_THREADS = '8'
  $version = & $leanExe --version
  if ($LASTEXITCODE -ne 0) { throw 'lean --version failed' }
  $version | Set-Content -Encoding utf8 -LiteralPath $log
  $revision = & git -C $math rev-parse HEAD
  if ($LASTEXITCODE -ne 0) { throw 'Cannot read the Mathlib revision' }
  if ($revision -ne 'c44e0c8ee63ca166450922a373c7409c5d26b00b') { throw 'Wrong Mathlib revision' }
  "Mathlib $revision" | Add-Content -Encoding utf8 -LiteralPath $log
  $files = @($modules | ForEach-Object { "StarProof/$_" }) + @('StarProof','Audit')
  if ((Get-ChildItem -File StarProof -Filter '*.lean').Count -ne $modules.Count) {
    throw 'Project module list and source tree differ'
  }
  $sources = @($files | ForEach-Object { "$_.lean" })
  $hits = Select-String -Path $sources -Pattern '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by|extern)\b' -CaseSensitive |
    Where-Object { $_.Line -notmatch '^\s*--' }
  if ($hits) { $hits | Out-String | Write-Output; throw 'Unexpected proof bypass or axiom' }
  foreach ($file in $files) {
    $src = "$file.lean"
    $obj = Join-Path $fresh "$file.olean"
    $sha = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash
    "Checking $src  SHA256=$sha" | Add-Content -Encoding utf8 -LiteralPath $log
    Write-Output "Checking $src"
    $result = & $leanExe -DwarningAsError=true -o $obj $src 2>&1
    $code = $LASTEXITCODE
    if ($result) {
      $result | Add-Content -Encoding utf8 -LiteralPath $log
      $result | Write-Output
    }
    if ($code -ne 0) { throw "Lean rejected $src" }
  }
  $axioms = @(Select-String -LiteralPath $log -Pattern 'depends on axioms:')
  if ($axioms.Count -ne 28) { throw 'Incomplete axiom report' }
  foreach ($line in $axioms) {
    if ($line.Line -notmatch '\[propext, Classical\.choice, Quot\.sound\]') {
      throw "Check unexpected dependency: $($line.Line)"
    }
  }
  $done = "PASS. $($files.Count) source files compiled from scratch. $($axioms.Count) axiom reports checked."
  $done | Add-Content -Encoding utf8 -LiteralPath $log
  Write-Output $done
  $replaySHA = (Get-FileHash -LiteralPath 'Replay.lean' -Algorithm SHA256).Hash
  "Checking Replay.lean  SHA256=$replaySHA" | Add-Content -Encoding utf8 -LiteralPath $log
  $result = & $leanExe --run Replay.lean 2>&1
  $code = $LASTEXITCODE
  $result | Add-Content -Encoding utf8 -LiteralPath $log
  $result | Write-Output
  if ($code -ne 0) { throw 'Kernel replay failed' }
} finally {
  Pop-Location
  $env:LEAN_PATH = $oldPath
  $env:LEAN_NUM_THREADS = $oldThreads
}
