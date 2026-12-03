#!/bin/bash
# V1 cold replay of K4D11 (105 modules) from .lean sources into an empty OUT dir, against the read-only
# upstream oleans of PR #244 (K4D12) and PR #237 (K4D13/KGLow/KGen), parity-checked first by
# tools/verify_upstream.py. Usage: replay.sh OUT (OUT must not exist; put it under /tmp). Every Lean start
# waits for sched/memacct.py effective_free >= 0 and goes through run_low_lean_candidate_v3.sh (via
# tools/compile_k4d11.py). Native, Neon review pending.
set -euo pipefail
OUT=${1:?OUT}; [ -e "$OUT" ] && { echo "OUT exists" >&2; exit 2; }
R=/workspace/research/STRC6
python3 -B "$R/k4d11/tools/verify_upstream.py"
mkdir -p "$OUT/src/K4D11" "$OUT/olean" "$OUT/setup"
MODS=$(cat "$R/k4d11/replay_modules.txt")
for m in $MODS; do cp "$R/k4d11/src/$(echo "$m" | tr . /).lean" "$OUT/src/K4D11/"; done
for m in $MODS; do
  while true; do
    e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p') || true
    [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting ($m)" >&2; sleep 30
  done
  python3 -B "$R/k4d11/tools/compile_k4d11.py" --phase Replay --need 600 --src-root "$OUT/src" \
    --extra-src-root "$OUT/src" --extra-src-root "$R/k4d12/src" --extra-src-root "$R/k4d13/src" \
    --extra-src-root "$R/kglow/src" --extra-src-root "$R/kgen/src" \
    --olean-root "$OUT/olean" --extra-olean-dir "$OUT/olean" --extra-olean-dir /tmp/K4D12/olean \
    --extra-olean-dir /tmp/K4D13/olean --extra-olean-dir /tmp/K4D13/kglow_olean --extra-olean-dir /tmp/K4D13/kgen_olean \
    --setup-root "$OUT/setup" --progress-md "$OUT/REPLAY_PROGRESS.md" "$m" > "$OUT/log_$m.txt" 2>&1 \
    || { echo "FAIL $m (see $OUT/log_$m.txt)"; exit 1; }
  head -1 "$OUT/log_$m.txt"
  grep -q "\] rc=0 " "$OUT/log_$m.txt" || { echo "FAIL rc $m"; exit 1; }
done
( cd "$OUT/olean" && find . -name '*.olean' | sort | xargs sha256sum ) > "$OUT/OLEAN_HASHES_replay.sha256"
# parity with the committed build manifest (Neon #265 MAJOR-2): dossier layout tools/../audit, else the working dir
M="$(cd "$(dirname "$0")" && pwd)/../audit/OLEAN_HASHES_build.sha256"; [ -f "$M" ] || M="$R/k4d11/OLEAN_HASHES_build.sha256"
if [ -f "$M" ]; then diff -u "$M" "$OUT/OLEAN_HASHES_replay.sha256" && echo "PARITY OK ($M)" || { echo "PARITY FAIL vs $M"; exit 1; }
else echo "no build manifest found; parity not checked"; fi
echo REPLAY_DONE   # then: audit/AuditAxioms.lean, audit/AuditTypes.lean, audit/hygiene.sh (see audit/VERIFY_NATIVE.md V2-V4)
