#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp summary.py REPLAY.log SPAN6.log "$d/"
c++ -std=c++17 -O3 exact.cpp -o "$d/exact"
set --
for j in 0 1 2; do timeout 360 "$d/exact" "$j" 3 > "$d/raw$j" & set -- "$@" "$!"; done
for pid; do wait "$pid"; done
cat "$d"/raw[012] | sort > "$d/out"
diff -u REPLAY.log "$d/out"
for w in 65555 66666 66676 77777 79777 96666 97777 XXXXX X99YX YX77Y YYYYY; do "$d/exact" 0 1 "$w"; done > "$d/control"
diff -u CONTROL.log "$d/control"
for w in Z7777 ZXXXX ZYYYY Z797Y 7777Z XXXXZ XXXZX YYYZY; do "$d/exact" 0 1 "$w" span6; done > "$d/span6"
diff -u SPAN6.log "$d/span6"
(cd "$d"; python3 summary.py) > "$d/summary"
diff -u SUMMARY.log "$d/summary"
cat "$d/summary"
