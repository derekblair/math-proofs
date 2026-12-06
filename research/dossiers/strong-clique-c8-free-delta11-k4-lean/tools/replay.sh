#!/bin/bash
# Cold source replay, both audits, hygiene, and mandatory K4D11 artifact parity.
# Usage: replay.sh OUT --lean /path/to/lean --mathlib-path "olean:directories"
# Optional: --wrap "memory-gated runner". OUT must not exist. No cache downloads.
set -euo pipefail
OUT=${1:?Usage: replay.sh OUT --lean PATH --mathlib-path PATH}
shift
R=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
M="$R/audit/OLEAN_HASHES_build.sha256"
[[ -s "$M" ]] || { echo "Missing or empty build manifest: $M" >&2; exit 1; }
[[ ! -e "$OUT" ]] || { echo "OUT exists: $OUT" >&2; exit 2; }
LEAN_BIN=''
MLP=''
WRAP=''
while (( $# )); do
  case "$1" in
    --lean|--mathlib-path|--wrap)
      [[ $# -ge 2 ]] || { echo "Missing value for $1" >&2; exit 2; }
      case "$1" in
        --lean) LEAN_BIN=$2 ;;
        --mathlib-path) MLP=$2 ;;
        --wrap) WRAP=$2 ;;
      esac
      shift 2 ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done
[[ -n "$LEAN_BIN" && -n "$MLP" ]] || {
  echo "Supply --lean (direct Lean 4.33.1 binary) and --mathlib-path (existing pinned cache)." >&2
  exit 2
}
bash "$R/lean/audit/hygiene.sh"
mkdir -p -- "$OUT/src"
OUT=$(cd -- "$OUT" && pwd)
UPSTREAM="$R/../strong-clique-c2k-free-general-k-4k-woodall-lean/lean"
cp -R -- "$UPSTREAM/KGen" "$UPSTREAM/KGLow" \
  "$R/../strong-clique-c8-free-delta13-k4-lean/lean/K4D13" \
  "$R/../strong-clique-c8-free-delta12-k4-lean/lean/K4D12" \
  "$R/lean/K4D11" "$OUT/src/"
python3 -B "$R/lean/replay_k4d11.py" \
  --lean "$LEAN_BIN" --mathlib-path "$MLP" --wrap "$WRAP" \
  --src "$OUT/src" --out "$OUT" \
  --audit "$R/lean/audit/AuditAxioms.lean" "$R/lean/audit/AuditTypes.lean"
(
  cd -- "$OUT/olean"
  find ./K4D11 -type f -name '*.olean' -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum
) > "$OUT/OLEAN_HASHES_replay.sha256"
diff -u -- "$M" "$OUT/OLEAN_HASHES_replay.sha256"
echo "PARITY OK ($M)"
bash "$R/lean/audit/hygiene.sh"
echo REPLAY_DONE
