#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
sha256sum -c SOURCE.sha256
c++ -O3 -std=c++17 BankExport.cpp -o "$d/export"
"$d/export" > "$d/bank"
python3 control.py "$d/bank"
if [ "${1:-}" = "--lean" ]; then
  lean --version
  lean --stdin < Rank4Exceptional.lean
fi
