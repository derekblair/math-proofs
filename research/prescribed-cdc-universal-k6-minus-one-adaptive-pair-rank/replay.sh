#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Cover.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 cover.cpp -o "$work/cover"
g++ -O3 -std=c++20 dnf.cpp -o "$work/dnf"
(cd "$work"; python3 "$here/geometry.py")
"$work/cover" "$work/ALL.in" > "$work/a"
"$work/dnf" "$work/ALL.in" > "$work/b"
grep -q '^passed 686/686 max 2774016 den 3145728' "$work/a"
grep -q '^passed 686/686 max 2774016 den 3145728' "$work/b"
sed '/^passed/d;s/ states .*//' "$work/a" > "$work/ax"
sed '/^passed/d;s/ terms .*//' "$work/b" > "$work/bx"
cmp "$work/ax" "$work/bx"
tail -1 "$work/a"
tail -1 "$work/b"
python3 fixture.py "$work/a"

python3 burnside.py
"${LEAN:-lean}" Kernel13.lean
