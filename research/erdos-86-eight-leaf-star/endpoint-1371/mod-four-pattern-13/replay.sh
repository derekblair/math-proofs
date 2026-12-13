#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node --check control.js
node control.js
python3 independent_control.py
python3 verify_internal.py
bash run_internal.sh 3
bash run_internal.sh 4
bash run_m2.sh 4
bash run_m2.sh exterior-hole
cat internal-{3,4}.verify m2-{4,exterior-hole}.verify
if [[ "${CHECK_REFERENCE_HASHES:-1}" = 1 ]]; then sha256sum -c CERTIFICATE-SHA256SUMS; fi
