#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++20 count_oriented.cc -o "$tmp/count"
python3 census_check.py "$tmp/count"
mkdir -p proof
xargs -a cases.txt -L1 -P "${JOBS:-1}" bash cert.sh
test "$(grep -l 'verified RUP' proof/*.verify | wc -l)" = 12
grep -h 'verified RUP' proof/*.verify
if [[ "${CHECK_REFERENCE_HASHES:-1}" = 1 ]];then sha256sum -c CERTIFICATE-SHA256SUMS;fi
