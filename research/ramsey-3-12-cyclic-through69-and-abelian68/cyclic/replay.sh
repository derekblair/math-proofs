#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -O3 -std=c++20 enumerate-large.cpp -o "$work/primary"
c++ -O3 -std=c++20 crosscheck-large.cpp -o "$work/cross"
"$work/primary" > "$work/primary.log"
"$work/cross" > "$work/cross.log"
cat "$work/primary.log" "$work/cross.log"
grep '^mask ' "$work/primary.log" | sort > "$work/one"
grep '^mask ' "$work/cross.log" | sort > "$work/two"
cmp "$work/one" "$work/two"
python3 verify63.py "$work/primary.log"
python3 verify68.py "$work/cross.log"
for mask in 633984 7881232; do
 c++ -O3 -std=c++20 -DMASK="$mask" overlap.cpp -o "$work/overlap-$mask"
 "$work/overlap-$mask"
done
for mask in 2668576 419496160; do
 c++ -O3 -std=c++20 -DMASK="$mask" overlap69.cpp -o "$work/overlap-$mask"
 "$work/overlap-$mask"
done
(cd "$work"; python3 "$OLDPWD/prep69.py" "$work/primary.log")
