#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/AuxiliaryLift.lean"
python3 "$d/facet-transport.py"
python3 "$d/crt-facet-lift.py"
