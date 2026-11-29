#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
base="$root/../integrity-six-three-chain-anchors"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$base"/{gen3.py,pair3.py,lpgen.py,fibre.cpp,mix.inc,exact-ordered.cpp,local-types.py} "$w"
cp "$root"/*.{cpp,inc,py} "$w"
cd "$w"
python3 gen3.py
python3 lpgen.py
python3 pair3.py 1
for p in fibre weak-smooth weak-exact weak-signatures signature-bound signature-count signature-exact weak-exact-audit; do
  g++ -O3 -std=c++17 "$p.cpp" -o "$p"
done
./fibre 1
./fibre 2
./weak-signatures 1 50000
./weak-signatures 2 60000
./signature-bound 1 250000 0 | tee bound1.out
./signature-bound 2 250000 0 | tee bound2.out
grep -F '1 max 30 calls 234684 capped 0' bound1.out
grep -F '2 max 33 calls 91666 capped 0' bound2.out
python3 weak-signature-audit.py
python3 weak-exact-audit.py
./weak-smooth 1 50000 0 0 20
timeout "${1:-8m}" ./weak-exact 1 20 | tee low1.out
grep -F 'exact 4753524 hits 4753524' low1.out
./weak-smooth 2 60000 0 0 16
timeout "${1:-8m}" ./weak-exact 2 16 | tee low2.out
grep -F 'exact 240273 hits 240273' low2.out
timeout "${1:-8m}" ./signature-exact 150000000 30 0 21 2>progress.out | tee high.out
grep -F 'calls 119093004 capped 0 exact 3284937 hits 3284937' high.out
