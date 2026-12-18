#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for source in project project-cover; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmp/$source"
done
"${LEAN:-lean}" Projection.lean
cd "$tmp"
python3 "$here/final_geometry.py" pairs
ALL_SCORES=1 ./project PAIRS.in 0 2 > PAIR-primary.log
ALL_SCORES=1 ./project-cover PAIRS.in 0 2 > PAIR-audit.log
sed '$d' PAIR-primary.log > pairs1
sed '$d' PAIR-audit.log > pairs2
cmp pairs1 pairs2
grep -q '^passed 1804/1808 max 4104192 den 3145728\( \|$\)' PAIR-primary.log
grep -q '^passed 1804/1808 max 4104192 den 3145728\( \|$\)' PAIR-audit.log
python3 "$here/final_geometry.py" caps
ALL_SCORES=1 ./project CAPS.in 0 2 > CAP-primary.log
ALL_SCORES=1 ./project-cover CAPS.in 0 2 > CAP-audit.log
grep -q '^passed 288/288 max 1769472 den 3145728\( \|$\)' CAP-primary.log
grep -q '^passed 288/288 max 1769472 den 3145728\( \|$\)' CAP-audit.log
grep "^SCORE " CAP-primary.log > caps1
grep "^SCORE " CAP-audit.log > caps2
cmp caps1 caps2
tail -n 1 PAIR-primary.log
tail -n 1 CAP-primary.log
