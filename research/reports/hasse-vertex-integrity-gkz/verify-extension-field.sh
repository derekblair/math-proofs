#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/ExtensionFibre.lean"
python3 "$d/balanced-transport.py"
python3 "$d/extension-field-fibre.py"
