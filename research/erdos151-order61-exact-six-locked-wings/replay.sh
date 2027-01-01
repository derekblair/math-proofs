#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c FILES.sha256
b=$(mktemp /tmp/order61-locked.XXXXXXXX)
trap 'rm -f "$b"' EXIT
c++ -std=c++17 -O3 check.cpp -o "$b"
"$b" | diff -u CONTROL.log -
