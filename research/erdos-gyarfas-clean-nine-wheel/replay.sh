#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"${CXX:-g++}" -O3 -std=c++20 probe.cpp -o "$d/check"
"$d/check" >"$d/cxx.log"
python3 independent.py >"$d/py.log"
cmp REPLAY.log "$d/cxx.log"
cmp REPLAY.log "$d/py.log"
cat REPLAY.log
"${LEAN:-lean}" WheelCharge.lean
