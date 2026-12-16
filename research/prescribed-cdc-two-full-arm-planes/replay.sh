#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in producer independent; do "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"; done
for s in 0 1 2 3; do
 ./producer "$s" 1000000
 ./independent "$s"
done
python3 "$D/geometry.py"
"${LEAN:-lean}" "$D/Coalesce.lean"
echo 'TWO FULL ARM FOUR-DIRECTION CONTACT REPLAY COMPLETE'
