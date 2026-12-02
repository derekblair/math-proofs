#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
trap 'rm -f "$d/proj" "$d/result"; rmdir "$d"' EXIT
g++ -O2 -std=c++17 proj.cc -o "$d/proj"
"$d/proj" >"$d/result"
cat "$d/result"
python3 topology.py <"$d/result"
python3 theta.py
