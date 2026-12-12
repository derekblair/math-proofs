#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
"${CXX:-c++}" -O3 -std=c++20 budget.cpp -o "$t/budget"
"${CXX:-c++}" -O3 -std=c++20 wheel-audit.cpp -o "$t/wheel"
"$t/wheel" | cmp ../erdos-gyarfas-innermost-triangle-ten-face/INDEPENDENT.log -
"$t/budget" | cmp BUDGET.log -
python3 budget.py | cmp INDEPENDENT.log -
cat BUDGET.log INDEPENDENT.log
"${LEAN:-lean}" Capacity.lean
