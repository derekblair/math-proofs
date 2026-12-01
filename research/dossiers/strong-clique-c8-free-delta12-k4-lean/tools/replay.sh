#!/bin/bash
# Cold replay of K4D12 (35 modules) from .lean sources into an empty OUT dir, against the 72 upstream
# oleans of PR #237 (K4D13/KGLow/KGen, parity-checked first by tools/verify_upstream.py).
# Usage: replay.sh OUT   (OUT must not exist). Every Lean start waits for sched/memacct.py effective_free >= 0
# and goes through run_low_lean_candidate_v3.sh (via tools/compile_k4d12.py). Native, Neon review pending.
set -euo pipefail
OUT=${1:?OUT}; [ -e "$OUT" ] && { echo "OUT exists" >&2; exit 2; }
R=/workspace/research/STRC6
python3 -B "$R/k4d12/tools/verify_upstream.py"
mkdir -p "$OUT/src/K4D12" "$OUT/olean" "$OUT/setup"
MODS=$(cat "$R/k4d12/replay_modules.txt")
for m in $MODS; do cp "$R/k4d12/src/$(echo "$m" | tr . /).lean" "$OUT/src/K4D12/"; done
for m in $MODS; do
  while true; do
    e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p')
    [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting ($m)" >&2; sleep 30
  done
  python3 -B "$R/k4d12/tools/compile_k4d12.py" --phase Replay --need 600 --src-root "$OUT/src" \
    --extra-src-root "$OUT/src" --extra-src-root "$R/k4d13/src" --extra-src-root "$R/kglow/src" --extra-src-root "$R/kgen/src" \
    --olean-root "$OUT/olean" --extra-olean-dir "$OUT/olean" --extra-olean-dir /tmp/K4D13/olean \
    --extra-olean-dir /tmp/K4D13/kglow_olean --extra-olean-dir /tmp/K4D13/kgen_olean \
    --setup-root "$OUT/setup" --progress-md "$OUT/REPLAY_PROGRESS.md" "$m" > "$OUT/log_$m.txt" 2>&1 \
    || { echo "FAIL $m (see $OUT/log_$m.txt)"; exit 1; }
  head -1 "$OUT/log_$m.txt"
done
( cd "$OUT/olean" && find . -name '*.olean' | sort | xargs sha256sum ) > "$OUT/OLEAN_HASHES_replay.sha256"
echo REPLAY_DONE
