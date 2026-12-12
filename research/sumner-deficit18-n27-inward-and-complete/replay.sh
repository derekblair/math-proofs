#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
pids=()
(python3 score-signature.py | node connected-core.js) >"$out/low" & pids+=("$!")
python3 high-score-hull.py >"$out/hull" & pids+=("$!")
KERNEL=./adaptive15.js node high-shell.js >"$out/high" & pids+=("$!")
python3 orbit-audit.py >"$out/census" & pids+=("$!")
for pid in "${pids[@]}"; do wait "$pid"; done
cat "$out"/{low,hull,high,census}
echo D18-N27-HOST51-POSITIVE-AND-SIGNED-CENSUS-PASS
