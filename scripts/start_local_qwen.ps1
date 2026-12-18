param(
    [string]$ApiUrl = 'http://127.0.0.1:11434',
    [string]$Model = 'qwen3.5:4b',
    [int]$TimeoutSeconds = 45,
    [int]$InferenceTimeoutSeconds = 300
)
$ErrorActionPreference = 'Stop'
$base = $ApiUrl.TrimEnd('/')
function Invoke-LocalApi($path, $body = $null, $timeout = 10) {
    if ($null -eq $body) { return Invoke-RestMethod -Uri "$base$path" -TimeoutSec $timeout }
    return Invoke-RestMethod -Uri "$base$path" -Method Post -ContentType 'application/json' -Body ($body | ConvertTo-Json -Depth 10) -TimeoutSec $timeout
}
$running = $false
try { $null = Invoke-LocalApi '/api/tags' $null 3; $running = $true } catch {}
if (-not $running) {
    $ollama = Get-Command ollama -ErrorAction Stop
    $process = Start-Process -FilePath $ollama.Source -ArgumentList 'serve' -PassThru -WindowStyle Hidden
    $deadline = (Get-Date).AddSeconds($TimeoutSeconds)
    while ((Get-Date) -lt $deadline) {
        if ($process.HasExited) { throw "ollama serve exited with code $($process.ExitCode). Check Ollama logs." }
        try { $null = Invoke-LocalApi '/api/tags' $null 2; $running = $true; break } catch { Start-Sleep -Milliseconds 500 }
    }
    if (-not $running) { throw "Ollama did not respond at $base within $TimeoutSeconds seconds." }
}
$tags = Invoke-LocalApi '/api/tags'
if ($Model -notin @($tags.models | ForEach-Object { $_.name })) { throw "Model $Model is not installed locally. No model was downloaded." }
try {
    $null = Invoke-LocalApi '/api/generate' @{ model=$Model; prompt=''; stream=$false; keep_alive='30m'; options=@{num_ctx=1024} } $InferenceTimeoutSeconds
    $test = Invoke-LocalApi '/api/generate' @{ model=$Model; prompt='Reply with OK only.'; stream=$false; think=$false; keep_alive='30m'; options=@{temperature=0; num_predict=32; num_ctx=1024} } $InferenceTimeoutSeconds
} catch {
    throw "Local model $Model did not complete preload/inference within $InferenceTimeoutSeconds seconds. GPU memory or CPU offload may be limiting. Ollama error: $($_.Exception.Message)"
}
if (-not $test.response) { throw "Model $Model loaded but inference returned no response." }
$loaded = Invoke-LocalApi '/api/ps'
$info = @($loaded.models | Where-Object { $_.name -eq $Model } | Select-Object -First 1)
Write-Host "Model: $Model | status: ready | API: $base"
Write-Host "Test response: $($test.response.Trim())"
if ($info.Count) { Write-Host "Loaded model: $($info[0].name) | size_vram: $($info[0].size_vram) bytes | expires: $($info[0].expires_at)" }
