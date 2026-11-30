#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Core.lean
python3 walk.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 audit.cpp -o "$work/audit"
"$work/audit" BASIS.out WITNESSES.txt
g++ -O3 -std=c++20 terminal.cpp -o "$work/terminal"
"$work/terminal" BASIS.out
if [ "${REGENERATE:-0}" = 1 ]; then
 g++ -O3 -std=c++20 main.cpp -o "$work/prod"
 (cd "$work"; ./prod 100000000 80000)
 cmp "$work/BASIS.out" BASIS.out
 cmp "$work/WITNESSES.txt" WITNESSES.txt
fi
