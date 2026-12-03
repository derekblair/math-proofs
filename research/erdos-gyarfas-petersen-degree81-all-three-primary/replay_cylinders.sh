#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 check_cylinder_masks.cc -o "$tmp/check"
python3 emit_cylinders.py | "$tmp/check"
