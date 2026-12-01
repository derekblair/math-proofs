#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 controls.py > "$d/control"
diff -u CONTROLS.log "$d/control"
python3 windows.py > "$d/windows"
diff -u WINDOWS.log "$d/windows"
cat "$d/control"
