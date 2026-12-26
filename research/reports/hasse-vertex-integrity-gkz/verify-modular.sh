#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/PrimeFibreUnits.lean"
python3 "$d/modular-moments.py"
python3 "$d/count-integrity.py"
