#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B verify_digons.py | diff -u DIGONS.log -
python3 -B verify_cactus.py | diff -u SPECTRA.log -
"${LEAN_BIN:-lean}" -j1 LocalControls.lean | diff -u LEAN.log -
