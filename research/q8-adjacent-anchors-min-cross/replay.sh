#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/min-cross-closed.py "$src"/k2-gen.py "$src"/k2.cpp "$src"/k2-verify.py "$src"/independent.py "$work/"
cd "$work"
python3 k2-gen.py >/dev/null
g++ -O3 -std=c++17 -Wall -Wextra k2.cpp -o search
./search < k2.in > k2.out
python3 k2-verify.py
python3 independent.py
