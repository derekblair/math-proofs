#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/SmallBoxFrobenius.lean"
python3 "$d/rational-coefficients.py"
python3 "$d/parikh-automata.py"
