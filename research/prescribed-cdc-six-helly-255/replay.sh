#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
repo="$(pwd)"
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
caps="$(realpath ../prescribed-cdc-four-circuit)"
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
C="${CXX:-c++}"
L="${LEAN:-lean}"
if (( $# == 1 )); then
    cp -- "$1" "$w/profiles.txt"
else
    "$C" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
    "$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
    (cd "$w"; sha256sum -c "$base/STATES.sha256")
    "$C" -O3 -std=c++20 "$term/export.cpp" -o "$w/export"
    "$w/export" "$w/states.txt" "$w/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
fi
(cd "$w"; sha256sum -c "$term/PROFILES.sha256")
cat "$caps"/states-* > "$w/caps.txt"
(cd "$w"; printf '%s\n' '92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7  caps.txt' | sha256sum -c)
cd "$repo/no-h"
python3 small_probe.py "$w/caps.txt" | diff -u SMALL.log -
"$C" -O3 -std=c++20 no_h.cpp -o "$w/noh"
"$w/noh" "$w/profiles.txt" "$w/noh-ghosts" 2>&1 | diff -u NOH.log -
test ! -s "$w/noh-ghosts"
cd "$repo/one-h"
for m in anchor_bounds screen_targets bkc_support audit_tables; do
    "$C" -O3 -std=c++20 "$m.cpp" -o "$w/$m"
done
"$w/audit_tables" | python3 audit_tables.py | diff -u AUDIT-TABLES.log -
"$w/anchor_bounds" "$w/profiles.txt" "$w/H-BOUNDS.txt" 2>&1 | diff -u H-BOUNDS.log -
"$w/screen_targets" "$w/H-BOUNDS.txt" "$w/H-RELATIVE.txt" 2>&1 | diff -u H-RELATIVE.log -
(cd "$w"; sha256sum -c "$repo/one-h/GENERATED.sha256")
python3 audit_relative.py "$w/H-BOUNDS.txt" "$w/H-RELATIVE.txt" | diff -u AUDIT-RELATIVE.log -
"$L" ReverseCut.lean | diff -u ReverseLean.log -
"$w/bkc_support" "$w/profiles.txt" "$w/H-RELATIVE.txt" "$w/ghosts" 2>&1 | diff -u BK-SUPPORT.log -
test ! -s "$w/ghosts"
