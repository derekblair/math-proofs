#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 profiles.py
python3 test_support.py geometric-support.txt
mkdir -p certified
{ for c in shared triangle tetra; do echo "$c $c"; done
  while read -r a b; do echo "disjoint-${a}-${b} disjoint $a $b"; done < <(python3 pairs.py)
} >certified/cases.txt
test "$(wc -l <certified/cases.txt)" = 15
xargs -a certified/cases.txt -L 1 -P "${JOBS:-1}" bash run_case.sh
test "$(grep -l 'verified RUP' certified/*.verify | wc -l)" = 15
grep -h 'verified RUP' certified/*.verify
if [[ "${CHECK_REFERENCE_HASHES:-1}" = 1 ]]; then sha256sum -c CERTIFICATE-SHA256SUMS; fi
