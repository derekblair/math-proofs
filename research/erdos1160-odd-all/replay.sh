#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
input=${GNU_TABLE:-}
if [ -z "$input" ]; then
  input=$tmp/gnu50000.txt
  curl --fail --silent --show-error --location 'https://raw.githubusercontent.com/olexandr-konovalov/gnu/9d360aceb949830c431277cd2d47ee01e5ef6df9/data/gnu50000.txt' -o "$input"
fi
python3 erdos1160-odd-all-low.py < "$input" > "$tmp/LOW.log"
diff -u erdos1160-odd-all-LOW.log "$tmp/LOW.log"
python3 erdos1160-odd-all-mixed.py > "$tmp/MIXED.log"
diff -u erdos1160-odd-all-MIXED.log "$tmp/MIXED.log"
echo ODD-ALL-NEW-WINDOWS-REPLAY-PASS
