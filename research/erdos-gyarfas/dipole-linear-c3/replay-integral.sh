#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra -Werror dipole-integral.cpp -o "$tmp/scan"
"$tmp/scan" 2 >"$tmp/log" 2>"$tmp/regen"
! grep -q 'not covered' "$tmp/log"
cmp integral-cert.txt "$tmp/regen"
python3 verify_integral.py "$tmp/regen"
