#!/bin/sh
set -eu
cd "$(dirname "$0")"; src=$PWD; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
sha256sum -c SOURCE.sha256
node ledger.js
for n in sole16 mixed412 mixed610 root-groups; do
  mkdir "$w/$n"
  base64 -d "assets/$n.tar.gz.b64" > "$w/$n.tar.gz"
  tar -xzf "$w/$n.tar.gz" -C "$w/$n"
done
(cd "$w/sole16"; sh replay.sh)
(cd "$w/mixed412"; sh replay-mixed.sh)
(cd "$w/mixed610"; sh replay.sh)
(cd "$src/pair79"; SOLE16_ARCHIVE="$w/sole16.tar.gz" CHECK_DEPS=1 MAXH=7 node - < group-replay.js >"$w/79.log" 2>&1;
 python3 -B independent-roster.py >"$w/79-independent.log";
 cmp "$w/79.log" GROUP-REPLAY.log; cmp "$w/79-independent.log" INDEPENDENT-ROSTER.log)
(cd "$w/root-groups"; sh replay-root.sh)
echo SUMNER-D18-COMPLETE-STABLE-ALL-REPLAYS-PASS
