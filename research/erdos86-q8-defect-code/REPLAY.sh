#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for s in weight12 odd-weight16; do g++ -O3 -std=c++17 -Wall -Wextra "$s.cpp" -o "$build/$s"; done
for s in weight12 odd-weight16; do "$build/$s"; done | diff -u EXPECTED.log -
