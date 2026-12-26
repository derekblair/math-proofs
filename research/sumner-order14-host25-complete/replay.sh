#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$root"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp shards.js join.js Sumner14Sharp.lean SharpBoth.lean "$w/"
cat DATA/feedback-*.txt >"$w/feedback.js"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
"${LEAN:-lean}" -o Sumner14Sharp.olean Sumner14Sharp.lean >FRESH-LEAN.log
"${LEAN:-lean}" SharpBoth.lean >>FRESH-LEAN.log
cmp FRESH-LEAN.log "$root/LEAN.log"
for i in 0 1; do
  RESUME=0 node --max-old-space-size=512 shards.js "$i" >"REPLAY$i.json"
  cmp "REPLAY$i.json" "$root/REPLAY$i.json"
done
HALL1=1 HALL6=1 RUN7=1 node --max-old-space-size=512 feedback.js >FEEDBACK.log
cmp FEEDBACK.log "$root/FEEDBACK.log"
node join.js >JOIN.log
cmp JOIN.log "$root/JOIN.log"
echo 'exact strict-two cohort replay and Lean star witness verified'
