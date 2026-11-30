#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/UnimodularVertex.lean"
python3 "$d/tu-windows.py"
