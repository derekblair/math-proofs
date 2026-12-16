#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Path.lean
"${LEAN:-lean}" Typed.lean
python3 control.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 classes.cpp -o "$work/producer"
(cd "$work"; ./producer "$here/BASIS.out" > ordered.out)
g++ -O3 -std=c++20 independent.cpp -o "$work/checker"
"$work/checker" BASIS.out WITNESSES.txt > "$work/audit.out"
awk '{print $1;print $2}' "$work/BAD.tsv" | sort -nu > "$work/X"
grep '^active ' "$work/audit.out" | cut -d' ' -f2 | sort -nu > "$work/Y"
cmp "$work/X" "$work/Y"
test "$(wc -l < "$work/X")" -eq 184
test "$(wc -l < "$work/BAD.tsv")" -eq 21818
head -1 "$work/ordered.out"
head -2 "$work/audit.out"
if [ -n "${SEEDS:-}" ]; then
  printf '9d2d8cb705e1d7a72edec7db6a14273b4406373b6e27ae2c17c1f1d7eb1250c1  %s\n' "$SEEDS" | sha256sum -c -
  g++ -O3 -std=c++20 footprint.cpp -o "$work/footprint"
  "$work/footprint" "$work/BAD.tsv" BASIS.out "$SEEDS" > "$work/footprint.log"
  head -2 "$work/footprint.log"
fi
