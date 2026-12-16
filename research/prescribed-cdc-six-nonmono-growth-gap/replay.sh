#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
python3 check.py
"${LEAN:-lean}" GrowthFixture.lean
