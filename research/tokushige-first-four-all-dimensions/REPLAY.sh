#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
sha256sum -c SOURCE.sha256
c++ -O3 -std=c++17 Check.cpp -o "$d/check"
c++ -O3 -std=c++17 Cross.cpp -o "$d/cross"
"$d/check" | diff -u EXACT.log -
"$d/cross" | diff -u CROSS.log -
