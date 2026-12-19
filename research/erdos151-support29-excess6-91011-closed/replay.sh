#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c UPSTREAM.sha256
first=../erdos151-surplus6-91011-58-and-three-spares
projection=../erdos151-support29-excess6-91011-projection
node union.js "$first/CENSUS.log" "$first/CLOSED.log" "$first/ADJ-REPLAY.log" "$first/SEVEN-REPLAY.log" "$projection/REPLAY.log" LAST.log | diff -u UNION.log -
bash replay-last.sh
