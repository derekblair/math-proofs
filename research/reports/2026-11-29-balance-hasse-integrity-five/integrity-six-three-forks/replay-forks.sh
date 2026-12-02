#!/usr/bin/env bash
set -euo pipefail
r="$(cd "$(dirname "$0")" && pwd)"
a="$r/../integrity-six-three-chain-anchors"
b="$r/../integrity-six-three-weak-anchors"
c="$r/../integrity-six-three-one-relation"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$a"/{gen3.py,pair3.py,lpgen.py,fibre.cpp,mix.inc,exact-ordered.cpp,local-types.py} "$w"
cp "$b"/{weak-signatures.cpp,signature-bound.cpp,weak-smooth.cpp,exact-ordered.inc} "$w"
cp "$c"/signature-ext.inc "$w"
cp "$r"/*.{cpp,py} "$w"
cd "$w"
python3 gen3.py
python3 lpgen.py
python3 pair3.py 2
for p in fibre weak-signatures signature-bound signature-fast-count weak-smooth weak-exact-vg-general signature-exact-general lambda-exact-audit; do
  g++ -O3 -std=c++17 "$p.cpp" -o "$p"
done
./fibre 3
./weak-signatures 3 60000
./signature-bound 3 500000 0 | tee bound.out
grep -F '3 max 30 calls 247511 capped 0' bound.out
python3 lambda-exact-audit.py
./weak-smooth 3 60000 0 0 20
timeout "${1:-8m}" ./weak-exact-vg-general 3 20 | tee low.out
grep -F 'exact 926170 hits 926170' low.out
timeout "${1:-8m}" ./signature-exact-general 300000000 30 0 21 3 2>high-progress.out | tee high.out
grep -F 'calls 91668970 capped 0 exact 1726819 hits 1726819' high.out
