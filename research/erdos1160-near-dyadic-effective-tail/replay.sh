#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
x=$(mktemp -d)
trap 'rm -rf "$x"' EXIT
for name in class2-core-joint defect-two-finite defect-two-joint near-dyadic-full-explicit; do
  python3 "erdos1160-$name-control.py" > "$x/$name.log"
  cmp "$x/$name.log" "erdos1160-$name-REPLAY.log"
  tail -n1 "$x/$name.log"
done
