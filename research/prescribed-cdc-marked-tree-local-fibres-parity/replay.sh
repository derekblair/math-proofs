#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp Tripod*.lean run.sh "$T/"
LEAN=${LEAN:-lean}
LEAN="$LEAN" bash "$T/run.sh" | diff -u TripodLean.log -
for pair in 'FibreTransfer FIBRE-TRANSFER' 'Promotion PROMOTION' 'KempeSpine KEMPE-SPINE' 'ParityMatching PARITY-MATCHING' 'TutteBudget TUTTE-BUDGET'; do
 read -r source log <<< "$pair"
 "$LEAN" "$source.lean" | diff -u "$log-LEAN.log" -
done
"$LEAN" SingletonCutFlux.lean | diff -u SCALAR-COLD.log -
python3 small_closure.py > "$T/python.rows" 2> "$T/python.log"
diff -u Python.log "$T/python.log"
diff -u expected.txt "$T/python.rows"
python3 promotion_control.py | diff -u PROMOTION-CONTROL.log -
python3 parity_matching_control.py | diff -u PARITY-MATCHING-CONTROL.log -
python3 global_parity_control.py | diff -u TUTTE-BUDGET-CONTROL.log -
echo COMPLETE
