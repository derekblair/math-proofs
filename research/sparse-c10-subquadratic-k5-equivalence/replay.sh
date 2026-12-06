#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 core10.py > "$t/blocks"
cmp "$t/blocks" BLOCKS.log
python3 plans.py > "$t/plans"
cmp "$t/plans" PLANS.log
echo C10-K5-SUBQUADRATIC-COLD-PASS
