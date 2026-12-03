#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
gzip -cd "$here/g5-affine-lines.txt.gz" >"$tmp/all"
test "$(wc -l <"$tmp/all")" = 199
"${PYTHON:-python3}" "$here/verify_affine_line.py" "$tmp/all"
"${PYTHON:-python3}" "$here/verify_rank3.py" "$here/g5-rank3-distinct-row-example.txt"
