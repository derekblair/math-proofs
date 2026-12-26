#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
table=${GNU_TABLE:-}
if [ -z "$table" ]; then
  table=$tmp/gnu50000.txt
  curl -fsSL 'https://raw.githubusercontent.com/olexandr-konovalov/gnu/9d360aceb949830c431277cd2d47ee01e5ef6df9/data/gnu50000.txt' -o "$table"
fi
python3 boundary.py < "$table" > "$tmp/BOUNDARY.log"
diff -u BOUNDARY.log "$tmp/BOUNDARY.log"
pids=()
for ranges in '14 49' '50 59' '60 93' '94 236'; do
  read -r lo hi <<< "$ranges"
  python3 -u mixed.py "$lo" "$hi" > "$tmp/MIXED-$lo-$hi.log" &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
for ranges in '14 49' '50 59' '60 93' '94 236'; do
  read -r lo hi <<< "$ranges"
  diff -u "MIXED-$lo-$hi.log" "$tmp/MIXED-$lo-$hi.log"
done
echo ODD-CUMULATIVE-EXACT-PASS
