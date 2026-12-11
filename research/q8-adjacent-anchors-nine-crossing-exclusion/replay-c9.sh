#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/min-cross-closed.py "$src"/c9-scout.py "$src"/c9-final.py "$src"/c9-code.cpp "$src"/c9-local-status.js "$src"/sharper-local.py "$src"/halo-exact.py "$src"/halo-check.cpp "$work/"
cd "$work"
g++ -O3 -std=c++17 -Wall -Wextra c9-code.cpp -o c9-code
python3 c9-final.py
node c9-local-status.js > c9-local-status.log
python3 sharper-local.py
python3 halo-exact.py
g++ -O3 -std=c++17 -Wall -Wextra halo-check.cpp -o halo-check
./halo-check
./halo-check halo-input/*.txt
