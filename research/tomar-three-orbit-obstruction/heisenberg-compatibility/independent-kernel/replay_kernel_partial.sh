#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash replay_exact.sh
python3 -B check_source_links.py
: "${LEAN:=lean}"
for f in Triangle.lean KAB.lean KAX.lean; do
  x=$("$LEAN" -j 1 -s 65536 "$f")
  printf '%s\n' "$x"
  if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' <<<"$x"; then exit 1; fi
done
