#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
p=$(mktemp -d)
trap 'rm -rf -- "$p"' EXIT
cd "$p"
for r in 1 2 3 4 5; do
    python3 -I "$src/generate.py" "$r" >"generator-$r.log"
    path="affine-strip-quasi-unipotent-$r-full-0.json"
    python3 -I "$src/check_quasi.py" "$r" "$path"
done
sha256sum -c "$src/CERTIFICATES.sha256"
