#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.py *.txt *.log PREREQUISITES.sha256 pilot-scopes "$d/"
cp ../eg-ew15-all-local-eleven/REPLAY.log "$d/MAX11.log"
base64 -d PILOT-RAW.tar.gz.b64 | tar -xzf - -C "$d"
cd "$d"
sha256sum -c PREREQUISITES.sha256
python3 audit_gap6.py > "$d/a"
diff -u GAP6-AUDIT.log "$d/a"
python3 summary.py > "$d/p"
diff -u PILOT.log "$d/p"
while read -r k m rest; do timeout 90 python3 -u blind.py "$k" "$m"; done < CLOSED.log > "$d/c" 2> "$d/stats"
diff -u CLOSED.log "$d/c"
cat "$d/p"
