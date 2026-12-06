#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/RowForcing.lean"
python3 "$d/moments.py"
python3 "$d/end-to-end.py"
python3 "$d/count-integrity.py"
