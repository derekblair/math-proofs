#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cat ../prescribed-cdc-four-circuit/states-* > "$w/four_mark_16digits.txt"
(cd "$w"; sha256sum -c "$OLDPWD/FOUR-STATES.sha256")
cp *.lean *.py four_witness.cpp CENSUS.log LITERAL.log native-replay.sh "$w/"
(cd "$w"; sh native-replay.sh)
