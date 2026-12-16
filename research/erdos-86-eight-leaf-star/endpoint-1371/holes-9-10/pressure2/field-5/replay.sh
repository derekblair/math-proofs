#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(not __debug__)'
: "${CADICAL:=cadical}"; : "${CXX:=c++}"; : "${CHECK_REFERENCE_HASHES:=1}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
"$CXX" -O3 -std=c++20 fast_rup.cc -o "$work/fast_rup"
for name in exact 2,2 2,4 4,4; do
    prefix="$work/p2-$name"
    if [[ "$name" == exact ]]; then extra=--exact
    else extra="--pair-fields=$name"; fi
    python3 positive19.py "$prefix.cnf" 2 pair --lex --mod4 --anomaly-anchor "$extra"
    rc=0
    "$CADICAL" --lrat --no-binary "$prefix.cnf" "$prefix.lrat" >"$prefix.solve" || rc=$?
    test "$rc" -eq 20
    "$work/fast_rup" "$prefix.cnf" <"$prefix.lrat"
    python3 verify_lrat.py "$prefix.cnf" "$prefix.lrat"
    if [[ "$CHECK_REFERENCE_HASHES" == 1 ]]; then
       (cd "$work"; grep -F "  p2-$name." "$OLDPWD/CERTIFICATE-SHA256SUMS" | sha256sum -c)
    fi
    rm -- "$prefix.cnf" "$prefix.lrat"
done
