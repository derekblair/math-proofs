#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cat ../prescribed-cdc-four-circuit/states-* > "$w/four_mark_16digits.txt"
(cd "$w"; sha256sum -c "$OLDPWD/FOUR-STATES.sha256")
python3 small_side.py "$w/four_mark_16digits.txt" | diff -u SMALL.log -
python3 caps.py | diff -u CAPS.log -
python3 three_shared.py "$w/four_mark_16digits.txt" | diff -u THREE-SHARED.log -
