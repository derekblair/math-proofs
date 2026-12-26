#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 audit.py | diff -u AUDIT.log -
while read -r w; do
  { STATUS_SET="$w" SKLOG=1 node packet-mate.js && echo "COLD_COMPLETE $w"; } | diff -u "WORD-$w.log" -
done < ROSTER.txt
