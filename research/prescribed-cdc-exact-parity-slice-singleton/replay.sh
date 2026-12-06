#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN:-lean}" SliceSummary.lean | diff -u SliceSummary.log -
PYTHONDONTWRITEBYTECODE=1 python3 literal.py | diff -u literal.log -
echo COMPLETE
