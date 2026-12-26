#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 block-control.py >"$d/block"
python3 targeted-scout.py >"$d/target"
python3 normal-scout.py >"$d/normal"
python3 simple-orbit-control.py >"$d/simple"
{
  cat "$d/block"
  grep '^ROW ' "$d/target"
  awk '!/^ROW / {print "NORMAL-THREE-ACTIVE", $1,$2,$3,$4}' "$d/target"
  awk '{print "NORMAL-COMPLETE", $1,$2,$3,$4}' "$d/normal"
  echo NO-FULL-ROW
} >"$d/actual"
diff -u ORIGINAL.log "$d/actual"
diff -u SIMPLE.log "$d/simple"
cat "$d/actual" "$d/simple"
