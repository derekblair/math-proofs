#!/usr/bin/env bash
set -euo pipefail
data="$(realpath "$1")"
cd "$(dirname "$0")"
: "${CXX:=c++}"; : "${JOBS:=4}"
test "$(sha256sum "$data" | cut -d' ' -f1)" = c79d47a87419ef28f413f926ecb1aa441907df96e4581c38f5ee3f0e3116a7b4
python3 -c 'import sys; sys.exit(not __debug__)'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
"$CXX" -O3 -std=c++20 -fopenmp census18.cc -o "$work/census18"
export OMP_NUM_THREADS="$JOBS"
"$work/census18" "$data" --raw | sha256sum >"$work/raw.sha256"
cmp "$work/raw.sha256" raw-census.sha256
python3 verify_ext.py "$data" >"$work/independent"
cmp "$work/independent" independent-census.txt
"$work/census18" "$data" >"$work/remaining"
"$work/census18" "$data" --reference-table >"$work/reference"
cmp "$work/remaining" "$work/reference"
cmp "$work/remaining" remaining18.txt
python3 orient.py "$work/remaining" >"$work/representatives"
cmp "$work/representatives" representatives.txt
python3 orient_ref.py "$work/remaining" >"$work/reference-representatives"
cmp "$work/reference-representatives" representatives.txt
