#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Core.lean
python3 control.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 word.cpp -o "$work/word"
"$work/word" filter > "$work/main"
g++ -O3 -std=c++20 audit.cpp -o "$work/audit"
"$work/audit" > "$work/audit.out"
cmp "$work/main" "$work/audit.out"
cmp "$work/main" WORDS.out
cat "$work/main"
