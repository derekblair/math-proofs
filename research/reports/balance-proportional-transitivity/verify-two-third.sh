#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --root="$d" "$d/TwoThirdTransitivity.lean"
python3 "$d/exact.py"
python3 "$d/majority.py"
