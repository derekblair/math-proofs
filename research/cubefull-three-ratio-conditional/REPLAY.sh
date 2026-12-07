#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 check-jets.py > "$t/jets"
python3 check-corners.py > "$t/corners"
cmp JETS.log "$t/jets"; cmp CORNERS.log "$t/corners"
cat "$t/jets" "$t/corners"
