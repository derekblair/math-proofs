#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Shaft.lean
python3 shaft.py
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT HUP INT TERM
python3 shaft.py --cert > "$tmp"
cmp "$tmp" STATES.txt
node audit.js STATES.txt
python3 model.py NEG.json | grep -F '{"full_rank_with_zero_rare": false, "robust": false, "root_spans": 39}'
python3 model.py POS.json | grep -F '{"full_rank_with_zero_rare": true, "robust": true, "root_spans": 108}'
python3 literal.py NEG.json POS.json > "$tmp"
grep -x 'NEG.json 512 0 1' "$tmp"
grep -x 'POS.json 4096 1640 4' "$tmp"
