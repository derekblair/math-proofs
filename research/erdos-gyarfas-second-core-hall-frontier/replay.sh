#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SOURCE.sha256
(cd dirty; python3 stars.py |cmp - STARS.log; python3 census.py projective|cmp - PROJECTIVE.log; python3 census.py zero|cmp - ZERO.log)
(cd fused; python3 verify.py |cmp - EXACT.log)
(cd bare5; python3 verify.py |cmp - EXACT.log)
(cd hall; python3 verify.py |cmp - EXACT.log)
echo EG-SECOND-CORE-HALL-FRONTIER-REPLAY-PASS
