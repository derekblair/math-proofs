#!/bin/bash
# Cold replay of K4D13 (+ the 21 KGen and 38 KGLow modules it reuses) from .lean sources into an empty OUT dir.
# Usage: replay.sh OUT   (OUT must not exist). Every Lean start waits for sched/memacct.py effective_free >= 0
# and then goes through run_low_lean_candidate_v3.sh (via tools/compile_k4d13.py).
set -euo pipefail
OUT=${1:?OUT}; [ -e "$OUT" ] && { echo "OUT exists" >&2; exit 2; }
R=/workspace/research/STRC6
mkdir -p "$OUT/src/KGen/CCKP43M" "$OUT/src/KGLow" "$OUT/src/K4D13" "$OUT/olean" "$OUT/setup"
MODS=$(cat "$R/k4d13/replay_modules.txt")
for m in $MODS; do
  pkg=${m%%.*}; rel=$(echo "$m" | tr . /).lean
  case $pkg in KGen) base=$R/kgen/src;; KGLow) base=$R/kglow/src;; K4D13) base=$R/k4d13/src;; esac
  mkdir -p "$(dirname "$OUT/src/$rel")"; cp "$base/$rel" "$OUT/src/$rel"
done
for m in $MODS; do
  while true; do
    e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p')
    [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting ($m)" >&2; sleep 30
  done
  python3 -B "$R/k4d13/tools/compile_k4d13.py" --phase Replay --need 600 --src-root "$OUT/src" \
    --extra-src-root "$OUT/src" --olean-root "$OUT/olean" --extra-olean-dir "$OUT/olean" \
    --setup-root "$OUT/setup" --progress-md "$OUT/REPLAY_PROGRESS.md" "$m" > "$OUT/log_$m.txt" 2>&1 \
    || { echo "FAIL $m (see $OUT/log_$m.txt)"; exit 1; }
  head -1 "$OUT/log_$m.txt"
done
( cd "$OUT/olean" && find . -name '*.olean' | sort | xargs sha256sum ) > "$OUT/OLEAN_HASHES_replay.sha256"
echo REPLAY_DONE
