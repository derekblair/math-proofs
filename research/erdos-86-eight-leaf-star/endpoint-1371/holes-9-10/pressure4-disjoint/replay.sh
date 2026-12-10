#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit(not __debug__)'
: "${CADICAL:=cadical}"
: "${CXX:=c++}"
: "${CHECK_REFERENCE_HASHES:=1}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
"$CXX" -O3 -std=c++20 fast_rup.cc -o "$work/fast_rup"
for i in {0..11}; do
  p="p3-disjoint$i"
  python3 positive19.py "$work/$p.cnf" 3 "disjoint$i" --lex --mod4 >"$work/$p.generate"
  rc=0
  "$CADICAL" --lrat --no-binary "$work/$p.cnf" "$work/$p.lrat" >"$work/$p.solve" || rc=$?
  test "$rc" -eq 20
  "$work/fast_rup" "$work/$p.cnf" <"$work/$p.lrat"
  python3 verify_lrat.py "$work/$p.cnf" "$work/$p.lrat"
done
if [ "$CHECK_REFERENCE_HASHES" = 1 ]; then
  (cd "$work"; sha256sum -c "$OLDPWD/CERTIFICATE-SHA256SUMS")
fi
