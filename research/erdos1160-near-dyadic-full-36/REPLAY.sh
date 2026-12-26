#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c ORIGINAL.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
{
  printf '%s\n' '$ python3 quotients.py'
  python3 quotients.py
  printf '\n%s\n' '$ python3 power-audit.py control.py'
  python3 power-audit.py control.py
} >"$d/current"
diff -u REPLAY.log "$d/current"
cat "$d/current"
