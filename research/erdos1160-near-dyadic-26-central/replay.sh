#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in small-26 joint-central; do
  python3 "erdos1160-near-dyadic-$name-control.py" > "$d/$name"
  cmp "$d/$name" "erdos1160-near-dyadic-$name-REPLAY.log"
  tail -1 "$d/$name"
done
