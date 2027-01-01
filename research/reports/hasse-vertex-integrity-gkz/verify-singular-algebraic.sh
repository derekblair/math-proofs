#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/RadialBranchArithmetic.lean"
python3 "$d/singular-algebraic.py"
