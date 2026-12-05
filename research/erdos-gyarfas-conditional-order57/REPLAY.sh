#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
node eg-arm57-girth-ten-moment-control.js | diff -u MOMENTS.log -
node eg-arm57-pure-c2-orbit-audit.js | diff -u C2-ORBIT.log -
for i in 0 12 24 36 48 60 72 84 96 108 120 132; do node eg-arm57-pure-c2-exact.js "$i" > "$d/fast-$i.log"; done
for i in 0 24 48 72 96 120; do node eg-arm57-pure-c2-cold.js "$i" > "$d/cold-$i.log"; done
python3 check-positive.py | diff -u C2-POSITIVE.log -
for k in 0 3; do
 g++ -std=c++20 -O3 "c$k-exact.cc" -o "$d/c$k"
 "$d/c$k" > "$d/c$k.log"
 diff -u "C$k.log" "$d/c$k.log"
 sed -E 's/if\(earlier\|\|/if(/' "c$k-exact.cc" > "$d/literal$k.cc"
 g++ -std=c++20 -O3 "$d/literal$k.cc" -o "$d/literal$k"
 "$d/literal$k" > "$d/literal$k.log"
 diff -u "C$k-NO-SYM.log" "$d/literal$k.log"
done
