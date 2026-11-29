#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 zero_fans.py | cmp - ZERO-FANS.log
python3 export_seeds.py | cmp - SEED-EXPORT.log
sha256sum -c SHA256SUMS >/dev/null
for src in exact reduced; do "${CXX:-g++}" -O3 -std=c++20 "$src.cpp" -o "$src"; done
out=$(mktemp -d)
export out
seq 0 15 | xargs -P "${JOBS:-4}" -I '{}' sh -ec 'case "$1" in 4|5) bin=reduced;; *) bin=exact;; esac; "./$bin" canonical "$1" 16 < MIX5.txt > "$out/$1.log"' sh '{}'
diff -r "$out" logs
python3 audit-hybrid.py | cmp - EXACT-CENSUS.log
python3 witness.py | cmp - WITNESS-VERIFIED.log
