#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
"$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=5 "$here/robust_unary.cpp" -o "$scratch/unary"
"$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=5 "$here/radius7_phase_binary.cpp" -o "$scratch/generate"
"$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=5 "$here/verify_radius7_phase.cpp" -o "$scratch/check"
"$scratch/unary" 6 >"$scratch/unary.jsonl"
test "$(wc -l <"$scratch/unary.jsonl" | tr -d '[:space:]')" = 1139
"$py" "$here/noninvariant_pool.py" 5 "$scratch/unary.jsonl" >"$scratch/pool"
"$scratch/generate" <"$scratch/pool" >"$scratch/pairs"
test "$(wc -l <"$scratch/pairs" | tr -d '[:space:]')" = 468360
"$scratch/check" <"$scratch/pairs"
