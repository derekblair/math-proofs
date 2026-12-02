#!/usr/bin/env bash
set -euo pipefail
r="$(cd "$(dirname "$0")" && pwd)"
a="$r/../integrity-six-three-chain-anchors"
b="$r/../integrity-six-three-weak-anchors"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$a"/{gen3.py,pair3.py,lpgen.py,fibre.cpp,mix.inc,exact-ordered.cpp,local-types.py} "$w"
cp "$b"/{weak-signatures.cpp,signature-bound.cpp,signature-count.cpp,weak-smooth.cpp,exact-ordered.inc} "$w"
cp "$r"/*.{cpp,inc,py} "$w"
cd "$w"
python3 gen3.py
python3 lpgen.py
python3 pair3.py 1
for s in fibre weak-signatures signature-bound signature-count weak-smooth weak-exact-vg signature-exact-fast signature-dfs-audit middle-exact-audit signature-top; do
  g++ -O3 -std=c++17 "$s.cpp" -o "$s"
done
./fibre 2
./weak-signatures 2 60000
./signature-bound 2 500000 0 | tee bound.out
grep -F '2 max 33 calls 91666 capped 0' bound.out
timeout "${1:-8m}" ./signature-count 2 350000000 0 | tee count.out
grep -F 'calls 102809837 capped 0' count.out
python3 signature-dfs-audit.py
python3 middle-exact-audit.py
./weak-smooth 2 60000 0 0 20
timeout "${1:-8m}" ./weak-exact-vg 2 20 | tee low.out
grep -F 'exact 2082114 hits 2082114' low.out
timeout "${1:-8m}" ./signature-exact-fast 350000000 33 0 21 2 2>sig2-progress.out | tee sig2-full.out
grep -F 'calls 102809837 capped 0 exact 5559528 hits 5559528' sig2-full.out
./signature-top 2 500000 0 33 > all-wide2.txt
test "$(wc -l < all-wide2.txt)" -eq 8
python3 wide-weak.py 2 all-wide2.txt | tee top.out
grep -F 'unbounded integers 8' top.out
