#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/CartierDigitArithmetic.lean"
python3 "$d/balanced-transport.py"
python3 "$d/cartier-coefficients.py"
python3 "$d/cartier-algebraic.py"
