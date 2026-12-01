#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
timeout 60 python3 panel.py > "$d/new"
diff -u PANEL.log "$d/new"
grep -E 'gauges|test probes|minimum abstract|2-event|triple|size filter 14' "$d/new"
