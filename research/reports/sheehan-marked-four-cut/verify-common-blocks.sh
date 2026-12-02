#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --root="$d" "$d/CommonBlockMarks.lean"
python3 "$d/replay-common-blocks.py"
