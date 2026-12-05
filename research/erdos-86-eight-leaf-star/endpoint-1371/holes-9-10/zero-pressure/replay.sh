#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit(not __debug__)'
data="${1:-opt19.txt}"
: "${CADICAL:=cadical}"
: "${CXX:=c++}"
: "${CHECK_REFERENCE_HASHES:=1}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 independent_geometry.py "$data" >"$work/geometry"
cmp "$work/geometry" independent-geometry.txt
"$CXX" -O3 -std=c++20 fast_rup.cc -o "$work/fast_rup"
while read -r i; do
  p="$(printf 'c%03d-p6' "$i")"
  python3 fixed19.py "$work/$p.cnf" "$i" 6 mod4 "$data" >"$work/$p.generate"
  rc=0
  "$CADICAL" --lrat --no-binary "$work/$p.cnf" "$work/$p.lrat" >"$work/$p.solve" || rc=$?
  test "$rc" -eq 20
  "$work/fast_rup" "$work/$p.cnf" <"$work/$p.lrat"
  python3 verify_lrat.py "$work/$p.cnf" "$work/$p.lrat"
done <cases-nine.txt
if [ "$CHECK_REFERENCE_HASHES" = 1 ]; then
  (cd "$work"; sha256sum -c "$OLDPWD/NINE-CERTIFICATE-SHA256SUMS")
fi
