#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
p=$(mktemp -d)
trap 'rm -rf -- "$p"' EXIT
cd "$p"
python3 -I "$src/generate.py" 2 42000 >generate.log
name=affine-strip-cubic-odd-2-full-0.json
python3 -I "$src/check.py" 2 "$name"
sha256sum -c "$src/CERTIFICATES.sha256"
