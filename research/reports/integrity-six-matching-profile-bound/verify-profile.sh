#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
lake env lean --version
lake env lean --root="$d" "$d/SignedProfileBound.lean"
lake env lean --root="$d" "$d/RoleDensity.lean"
python3 "$d/role-replay.py"
