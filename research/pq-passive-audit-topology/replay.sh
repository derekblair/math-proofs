#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 check.py
node deletion64.mjs
lean PassiveAuditTopology.lean
lean PassiveRouting.lean
