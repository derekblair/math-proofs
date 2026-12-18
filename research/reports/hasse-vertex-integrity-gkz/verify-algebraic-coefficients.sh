#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/BinaryTreeProductionSize.lean"
python3 "$d/cfg-parikh.py"
