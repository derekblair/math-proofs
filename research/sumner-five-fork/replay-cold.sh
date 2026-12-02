#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum --quiet -c FILES.sha256
D="$(mktemp -d /tmp/five-fork-alt.XXXXXX)"
trap 'rm -rf "$D"' EXIT
timeout 30s python3 cold_alternative.py "$D"
cp WORDS456.txt FORK-SUPPORT.log "$D"/
(
cd "$D"
timeout 30s g++ -std=c++17 -O3 fork-support.cpp -o support
timeout 30s ./support > alt-support.log
cmp alt-support.log FORK-SUPPORT.log
timeout 30s g++ -std=c++17 -O3 fork-target.cpp -o target
timeout 30s ./target > alt-target.log
)
cmp "$D/alt-target.log" FORK-TARGET.log
python3 residual.py | diff - SCOPED.log
echo 'Exact alternate credit-bucket and independent median model replay matched all signatures'
