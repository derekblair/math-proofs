#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
p=$(mktemp -d)
trap 'rm -rf -- "$p"' EXIT
cd "$p"
python3 -I "$src/generate.py" 2 -2 80000 >generation.log
sha256sum -c "$src/CERTIFICATES.sha256"
python3 -I "$src/check.py" 2 -2 other-odd-period-2--2.json
