#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
python3 controls.py
bash build.sh LocalLift.lean
bash build.sh LocalProduct.lean
