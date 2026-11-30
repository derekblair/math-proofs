#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 verify.py > "$d/VERIFY.log"
cmp VERIFY.log "$d/VERIFY.log"
"${LEAN:-lean}" -j1 RookCut.lean > "$d/LEAN.log"
cmp LEAN.log "$d/LEAN.log"
"${LEAN:-lean}" -j1 FailProne.lean > "$d/FAIL-PRONE.log"
cmp FAIL-PRONE.log "$d/FAIL-PRONE.log"
cat "$d/VERIFY.log" "$d/LEAN.log" "$d/FAIL-PRONE.log"
