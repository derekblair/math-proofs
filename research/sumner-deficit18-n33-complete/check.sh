#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
node model-control.js
python3 neg-control.py
node literal63.js --test
node general33.js "$work/groups.ndjson" 7 >"$work/group-stats.json"
diff -u GROUP-REFERENCE.json "$work/group-stats.json"
diff -u OPEN-PROFILES.ndjson "$work/groups.ndjson"
python3 expand.py <"$work/groups.ndjson" >"$work/all.ndjson"
node literal-cross.js "$work/all.ndjson" 4134
grep -v '"k":"16"' "$work/all.ndjson" >"$work/other.ndjson"
grep '"k":"16"' "$work/all.ndjson" >"$work/sole.ndjson"
test "$(wc -l <"$work/other.ndjson")" -eq 1403
test "$(wc -l <"$work/sole.ndjson")" -eq 2731
node literal63.js "$work/other.ndjson" 8 3 >"$work/other.json"
pids=()
for i in 0 1 2 3; do
  awk -v k="$i" '(NR-1)%4==k' "$work/sole.ndjson" >"$work/sole-$i.ndjson"
  node literal63.js "$work/sole-$i.ndjson" 8 3 >"$work/sole-$i.json" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
node summarize.js "$work/other.json" "$work"/sole-{0,1,2,3}.json >"$work/lit-summary.log"
diff -u LITERAL-REFERENCE.log "$work/lit-summary.log"
cat "$work/lit-summary.log"
echo D18-N33-HOST63-COMPLETE-PASS
