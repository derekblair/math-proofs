#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
for x in NormalCapacity WilsonLift MixedRadixLift; do
  lake env lean --root="$d" "$d/$x.lean"
done
python3 "$d/replay.py"
python3 "$d/small-contiguity.py"
