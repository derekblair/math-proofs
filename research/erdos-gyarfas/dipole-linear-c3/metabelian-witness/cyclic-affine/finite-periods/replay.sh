#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
p=$(mktemp -d)
trap 'rm -rf -- "$p"' EXIT
cd "$p"
for d in 3 4 5 6 7 8; do
    python3 -I "$src/generate.py" "$d" >"generate-$d.log"
    python3 -I "$src/check.py" "$d" "affine-strip-width2-$d-full-0.json"
done
sha256sum -c "$src/CERTIFICATES.sha256"
