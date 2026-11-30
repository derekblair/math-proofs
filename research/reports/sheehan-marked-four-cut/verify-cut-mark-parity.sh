#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
lake env lean --root="$d" "$d/CutMarkParity.lean"
g++ -std=c++20 -O3 "$d/transfers-patterns.cpp" -o "$w/transfer"
"$w/transfer" 9 > "$w/supports"
python3 "$d/verify-supports.py" "$w/supports"
python3 "$d/parity-model.py"
