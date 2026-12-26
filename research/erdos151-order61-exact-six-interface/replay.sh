#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c FILES.sha256
b=$(mktemp /tmp/order61-multi.XXXXXXXX)
trap 'rm -f "$b"' EXIT
c++ -std=c++17 -O3 multi.cpp -o "$b"
"$b" | diff -u MULTI.log -
python3 independent.py | diff -u INDEPENDENT.log -
