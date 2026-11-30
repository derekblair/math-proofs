#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
python3 check.py >"$out/VERIFY.log"
"${LEAN:-lean}" -j1 Correction.lean >"$out/LEAN.log"
cmp VERIFY.log "$out/VERIFY.log"
cmp LEAN.log "$out/LEAN.log"
cat "$out/VERIFY.log" "$out/LEAN.log"
