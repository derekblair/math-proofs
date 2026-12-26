#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
check() (
 cd "$1"
 sha256sum -c SEALED.sha256 >&2
 python3 control.py > "$w/$2"
 cmp "$w/$2" REPLAY.log
)
check cutoff-1024 ck1024 & p1=$!
check cutoff-512 ck512 & p2=$!
check . ck384 & p3=$!
wait "$p1"; wait "$p2"; wait "$p3"
cat "$w/ck1024" "$w/ck512" "$w/ck384"
echo ERDOS1160-EXACT-384-TAIL-CHAIN-PASS
