#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --fresh ]]; then
 tmp=$(mktemp -d)
 trap 'rm -rf "$tmp"' EXIT
 g++ -O3 -std=c++20 two-center.cpp -o "$tmp/check"
 "$tmp/check" > "$tmp/out"
 cmp "$tmp/out" E0.txt
fi
python3 check.py
