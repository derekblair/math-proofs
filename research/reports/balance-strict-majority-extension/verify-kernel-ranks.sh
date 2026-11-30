#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
out="${2:?new output directory required}"
mkdir -- "$out"
out="$(cd -- "$out" && pwd)"
python3 "$here/make-kernel-batches.py" "${1:?ranks.txt required}" "$out"
export TMPDIR="$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
cd "$out"
cp "$here/StrictMajority.lean" .
lean -o StrictMajority.olean StrictMajority.lean
lean -o RankBatches.olean RankBatches.lean
printf '%s\n' RankBlock*.lean | xargs -r -n1 -P "${JOBS:-4}" sh -c 'f="$1"; lean -o "${f%.lean}.olean" "$f" > "${f%.lean}.log" 2>&1' sh
lean AllRanks.lean
