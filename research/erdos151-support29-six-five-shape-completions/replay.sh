#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 audit.py | diff -u AUDIT.log -
for w in 000030 002300 003030 200030 202300 300000; do
  { STATUS_SET="$w" SKLOG=1 node packet-mate.js && echo "COLD_COMPLETE $w"; } | diff -u "WORD-$w.log" -
done
