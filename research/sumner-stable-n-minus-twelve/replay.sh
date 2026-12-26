#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 inventory.py
pids=()
p() {
  label=$1; shift
  if [[ -s "$label.json" ]] && node -e "JSON.parse(require('fs').readFileSync('$label.json','utf8'))"; then return; fi
  timeout 600 node width-scout.js "$@" >"$label.tmp" 2>"$label.log" &
  pids+=("$!:$label")
}
for s in 0 1 2 3; do p "s1-$s" 1 1 "$s" 4; done
p s2-2 2 2
p s3-3 3 3
p s4-5 4 5
p s6-11 6 11
bad=0
for q in "${pids[@]}"; do
  pId=${q%%:*}; label=${q#*:}
  if wait "$pId"; then mv "$label.tmp" "$label.json"; else bad=1; fi
done
python3 join.py
exit "$bad"
