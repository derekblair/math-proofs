#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -u palette.py
g++ -O3 -std=c++17 triples.cpp -o "$tmp/triples"
"$tmp/triples"
