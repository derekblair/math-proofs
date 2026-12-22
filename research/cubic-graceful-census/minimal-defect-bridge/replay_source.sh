#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
src=$PWD; cd "$tmp"
"${CXX:-c++}" -O3 -std=c++20 "$src/batch.cpp" -o batch
"${CXX:-c++}" -O3 -std=c++20 "$src/search.cpp" -o search
python3 -B "$src/verify_source.py" "${1:?absolute path to pinned nauty geng}" "${2:-all}"
