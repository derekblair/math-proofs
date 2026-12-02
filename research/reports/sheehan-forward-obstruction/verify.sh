#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/ForwardGadget.lean"
python3 "$d/replay.py"
