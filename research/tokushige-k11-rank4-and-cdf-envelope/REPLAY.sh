#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
sha256sum -c SOURCE.sha256
c++ -O3 -std=c++17 BankExport.cpp -o "$d/export"
"$d/export" > "$d/banks"
python3 Envelope.py "$d/banks" "$d/hulls" | diff -u EXACT.log -
diff -u HULLS.json "$d/hulls"
if [ "${1:-}" = "--lean" ]; then
  lean --version
  cat WeightedNatLaw.lean WeightedInterval.lean | lean --stdin
  lean -j 1 -M 3000 --stdin < Rank4Full.lean
fi
