#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 near_origin.py
mkdir -p proof
xargs -a cases.txt -L1 -P "${JOBS:-1}" bash cert.sh
test "$(grep -l 'verified RUP' proof/*.verify | wc -l)" = 11
grep -h 'verified RUP' proof/*.verify
if [[ "${CHECK_REFERENCE_HASHES:-1}" = 1 ]];then sha256sum -c CERTIFICATE-SHA256SUMS;fi
