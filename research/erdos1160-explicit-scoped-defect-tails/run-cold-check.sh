#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
(cd bridge; sha256sum -c SEALED.sha256)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 control.py >"$d/main"
python3 bridge/control.py pinned-low/control.py >"$d/bridge"
diff -u REPLAY.log "$d/main"
diff -u bridge/REPLAY.log "$d/bridge"
cat "$d/main" "$d/bridge"
