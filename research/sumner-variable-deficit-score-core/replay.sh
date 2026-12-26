#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d "${TMPDIR:-/tmp}/sumner-score-core.XXXXXXXX")
trap 'rm -rf "$d"' EXIT HUP INT TERM
g++ -O3 -std=c++20 "$src/controls.cpp" -o "$d/controls"
"$d/controls" >"$d/CONTROLS.log"
cmp "$d/CONTROLS.log" CONTROLS.log
cat "$d/CONTROLS.log"
