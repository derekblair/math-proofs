#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 proper3_center.py
python3 support3_independent.py
"${LE:-lean}" Support3Center.lean
