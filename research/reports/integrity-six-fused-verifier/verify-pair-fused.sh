#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf -- "$w"' EXIT
lake env lean --root="$d" "$d/StopBefore.lean"
g++ -std=c++20 -O3 -DNDEBUG "$d/literal-pair-baseline.cpp" -o "$w/base" -lgmpxx -lgmp
g++ -std=c++20 -O3 -DNDEBUG "$d/literal-pair-fused.cpp" -o "$w/fused" -lgmpxx -lgmp
if [[ $# > 0 ]]; then cp -- "$1" "$w/rows"; else python3 "$d/pair-fused-fixtures.py" >"$w/rows"; fi
for v in base fused; do
    { time -p "$w/$v" emit <"$w/rows" >"$w/$v.out"; } 2>"$w/$v.log"
    test "$(wc -l <"$w/$v.out")" -eq "$(wc -l <"$w/rows")"
    cat "$w/$v.log"
done
cmp "$w/base.out" "$w/fused.out"
sha256sum "$w/rows" "$w/fused.out" | awk '{print $1}'
