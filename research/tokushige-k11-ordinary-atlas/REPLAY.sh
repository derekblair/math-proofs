#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 census.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra reference.cpp -o "$build/reference"
python3 verify-safe.py "$build/reference" | diff -u SAFE-COLD.log -
