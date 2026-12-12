#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$src/solve.py" -k3 --ops 100000 --certificate complete.json
python3 "$src/audit.py" complete.json
# The bounded six-mark control must stop explicitly, not say noflow.
set +e
python3 "$src/solve.py" -k6 --ops 200
status=$?
set -e
test "$status" -eq 3
# k4 no-core alone, then deliberately stop before the slower Python path closure.
set +e
python3 "$src/solve.py" -k4 --ops 46495 | tee four-reference.log
status=${PIPESTATUS[0]}
set -e
test "$status" -eq 3
grep -F 'no-common-edge mode complete ops 46495' four-reference.log
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$src/colour4.cpp" -o colours
"$cxx" -O3 -std=c++20 "$src/caps4.cpp" -o caps
"$cxx" -O3 -std=c++20 "$src/audit4.cpp" -o audit4
"$cxx" -O3 -std=c++20 "$src/stratified4.cpp" -o stratified
./colours states.txt labelled.txt transitions.txt recipes.txt
./caps labelled.txt recipes.txt caps.txt
./audit4
./stratified labelled.txt recipes.txt caps.txt
"${LEAN:-lean}" "$src/CoreClip.lean"
echo 'EXACT TYPED CORE PROCEDURE REPLAY COMPLETE (six remains unknown)'
