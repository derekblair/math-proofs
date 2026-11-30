#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Transition.lean
"${LEAN:-lean}" KernelTen.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for s in path path-audit tt tt-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$s.cpp" -o "$tmp/$s"
done
python3 tt-groups.py > "$tmp/groups"
cd "$tmp"
./tt < groups > tt.primary
./tt-audit < groups > tt.independent
cmp tt.primary tt.independent
[ "$(awk 'BEGIN{a=0}{if($6>a)a=$6}END{print a}' tt.primary)" = 16384 ]
./path path.scores
./path-audit path.independentscores
cmp path.scores path.independentscores
printf '%s  %s\n' 88d3b98e45921f5c49780bd6ab24567e51f8d5d0df330dacebdb99a2641aacf1 path.scores | sha256sum -c -
