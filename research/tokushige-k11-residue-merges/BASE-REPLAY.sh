#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c BASE.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
g++ -std=c++20 -O3 symmetry.cpp -o "$build/symmetry"
python3 full-base.py "$build/symmetry" | diff -u FULL-BASE.log -
