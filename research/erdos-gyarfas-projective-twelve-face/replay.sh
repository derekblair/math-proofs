#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
"${CXX:-c++}" -O3 -std=c++20 wheel-incremental.cpp -o "$t/a"
"${CXX:-c++}" -O3 -std=c++20 wheel-independent.cpp -o "$t/b"
"$t/a" | cmp BOTH-SCOPES.log -
"$t/b" | cmp TWELVE.log -
sed -n '/^5 centered 16807/,$p' BOTH-SCOPES.log | cmp WHEELS.log -
export PYTHONDONTWRITEBYTECODE=1
python3 disk_verify.py
python3 verify.py
"${LEAN:-lean}" ExactOrder.lean
