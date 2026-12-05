#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
STATUS_SET=200020,200230 SKLOG=1 node packet-mate.js | diff -u REPLAY.log -
STATUS_SET="$(cat STATUS-ULTRA-DONE5.csv)" SKLOG=1 node packet-final.js | diff -u FIVE.log -
python3 audit.py | diff -u AUDIT.log -
