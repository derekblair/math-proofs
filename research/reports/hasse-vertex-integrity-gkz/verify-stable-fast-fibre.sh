#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/StablePrecision.lean"
python3 "$d/matrix-factorial.py"
python3 "$d/row-polynomial-pencils.py"
python3 "$d/stable-fast-fibre.py"
