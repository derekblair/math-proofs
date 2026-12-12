#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node nine-edge-637-320-dispatch.js "${1:-../sparse-short-paths-boat-count/INV.log}" "${2:-../sparse-p11-k5-same-input-isolation/INV.log}"
node nine-edge-637-320-boat-check.js
