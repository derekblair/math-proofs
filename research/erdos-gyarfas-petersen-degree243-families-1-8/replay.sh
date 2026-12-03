#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 check_cylinder_masks.cc -o "$tmp/check"
python3 ../erdos-gyarfas-doubled-square-pure-connector-three-lifts/verify.py
python3 ../erdos-gyarfas-scale8-split3-three-lifts/verify.py
python3 verify_holdouts.py
python3 emit.py | "$tmp/check"
