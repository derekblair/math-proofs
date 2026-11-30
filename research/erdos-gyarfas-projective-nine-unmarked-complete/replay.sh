#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
compare() {
 local expected=$1 got
 shift
 got=$("$@")
 printf '%s\n' "$got" | cmp - "$expected"
 printf '%s\n' "$got"
}
(cd t-zero-one; sha256sum -c SOURCE.sha256 && bash replay.sh
 compare Q3-EXACT.log python3 check-q3.py)
(cd t-two; sha256sum -c FULL-SOURCE.sha256
 compare EXACT.log python3 check.py
 compare EXACT-NOSQUARE.log python3 check-nosquare.py)
(cd t-two-independent; compare EXACT.log python3 check.py)
(cd t-three-or-more; sha256sum -c SOURCE.sha256
 compare EXACT.log python3 check.py)
echo PROJECTIVE-NINE-UNMARKED-COMPLETE-CONTROLS-PASS
