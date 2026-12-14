#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
p=$(mktemp -d)
trap 'rm -rf -- "$p"' EXIT
cd "$src"
sha256sum -c SHA256SUMS
python3 -I small_cases.py >"$p/small-cases.txt"
cmp SMALL-CASES.txt "$p/small-cases.txt"
python3 -B verify.py
