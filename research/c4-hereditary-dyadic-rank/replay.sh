#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -I replay.py
python3 check_sparse.py
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then lean TaggedBlock.lean; fi
