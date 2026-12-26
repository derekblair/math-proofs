#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
node model-control.js
python3 neg-control.py
node literal51.js --test
node group27.js "$w/groups.ndjson" 7 >"$w/groups.json"
diff -u GROUP-REFERENCE.json "$w/groups.json"
diff -u OPEN-PROFILES.ndjson "$w/groups.ndjson"
python3 expand27.py <"$w/groups.ndjson" >"$w/all.ndjson"
node literal-cross.js "$w/all.ndjson" 4134
grep -v '"k":"16"' "$w/all.ndjson" > "$w/other.ndjson"
grep '"k":"16"' "$w/all.ndjson" > "$w/sole.ndjson"
test "$(wc -l <"$w/other.ndjson")" -eq 1403
test "$(wc -l <"$w/sole.ndjson")" -eq 2731
node literal51.js "$w/other.ndjson" 8 3 >"$w/other.json" &
pids=("$!")
for i in 0 1 2 3; do
  awk -v k="$i" '(NR-1)%4==k' "$w/sole.ndjson" > "$w/sole-$i.ndjson"
  node literal51.js "$w/sole-$i.ndjson" 8 3 > "$w/sole-$i.json" &
  pids+=("$!")
done
for pid in "${pids[@]}";do wait "$pid";done
node summarize27.js "$w/other.json" "$w"/sole-{0,1,2,3}.json >"$w/literal.json"
diff -u LITERAL-REFERENCE.json "$w/literal.json"
echo D18-N27-HOST51-ALL-RESIDUAL-LITERALS-PASS
