#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -I replay.py
lean Amortization.lean
lean Sharp60.lean
