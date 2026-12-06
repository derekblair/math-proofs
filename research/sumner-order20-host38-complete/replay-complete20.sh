#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "${1:?destination}"; dest="$(cd "$1" && pwd)"
mode="${2:-batch}"; [[ $mode == batch || $mode == cold ]]
data="$dest/data"; result="$dest/terminal"
# Persist roster/binary seal before the restartable shutter.
if [[ ! -e $dest/prepared ]]; then
  bash "$root/full20-source/prepare20.sh" "$data"
  bash "$root/full20-source/seal-bins20.sh"
  cmp "$data/INPUTS20.sha256" "$root/receipts/INPUTS20.sha256"
  touch "$dest/prepared"
fi
bash "$root/full20-source/launch20.sh" "$data" "$mode"
python3 "$root/full20-source/verify20.py" "$data" "$mode" > "$dest/first-prefix.log"
grep -Eq '^remaining \{.pending.: 0,' "$dest/first-prefix.log"
mapfile -t jobs < <(awk '$1=="DEFERRED"{print $2,$3,$4,$5}' "$dest/first-prefix.log" | sort -n -k1,1 -k2,2)
(( ${#jobs[@]}<=4 )) || { echo 'too many deferred parents';exit 4; }
for j in "${jobs[@]}"; do
  read -r l a b n <<<"$j"
  (( n>25000 )) || { echo 'not a raw-cap deferral';exit 5; }
  bash "$root/resolve-deferred20.sh" "$data" "$l" "$a" "$mode"
done
python3 "$root/full20-source/verify20.py" "$data" "$mode" > "$dest/final-prefix.log"
cmp "$dest/final-prefix.log" "$root/receipts/FULL20-VERIFIED-L9-17.log"
N20_AUDIT_KEY="$mode" bash "$root/finish-multicore20.sh" "$data" "$dest/final-prefix.log" "$result"
test ! -s "$result/AFTER-MULTICORE.ndjson"
python3 "$root/compare20.py" "$data" "$mode"
for f in LITERAL-AUDIT.log MULTICORE.log INDEPENDENT.log AFTER-MULTICORE.ndjson; do cmp "$result/$f" "$root/receipts/$f"; done
echo 'REPRODUCED host38 leaves9–17 primary arithmetic, exact streams and terminal proof'
