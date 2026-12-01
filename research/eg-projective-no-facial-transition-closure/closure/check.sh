#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -u abstract.py
g++ -O3 -std=c++17 solve.cpp -o "$work/solve"
python3 -u encode.py | "$work/solve"
