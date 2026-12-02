#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -u regions.py
work=$(mktemp -d)
trap 'rm -rf "$work" shapes.jsonl' EXIT
g++ -O3 -std=c++17 fast.cpp -o "$work/fast"
python3 -u encode.py | "$work/fast" | tee "$work/actual"
diff -u EXPECTED_FAST.log "$work/actual"
# Independent Python enumeration is optional (~several minutes).
if [[ "${1:-}" == --python ]]; then python3 -u patch.py; fi
