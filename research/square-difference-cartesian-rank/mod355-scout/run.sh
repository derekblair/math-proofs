#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
b=$(mktemp)
trap 'rm -f "$b"' EXIT
g++ -O2 -std=c++20 chains.cc -o "$b"
"$b"
python3 bound.py
