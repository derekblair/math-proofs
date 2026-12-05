#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 verify.py > "$d/VERIFY.log"
cmp VERIFY.log "$d/VERIFY.log"
"${LEAN:-lean}" -j1 HallSketch.lean > "$d/LEAN.log"
cmp LEAN.log "$d/LEAN.log"
cat "$d/VERIFY.log" "$d/LEAN.log"
