#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 profiles.py
python3 audit_physical.py
"${LEAN:-lean}" Profiles.lean
