#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
"${CXX:-c++}" -O3 -std=c++20 independent-wheel.cpp -o "$t/wheel"
"$t/wheel" | cmp WHEELS.log -
PYTHONDONTWRITEBYTECODE=1 python3 verify.py
"${LEAN:-lean}" ExactOrder.lean
