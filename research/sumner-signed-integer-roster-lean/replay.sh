#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"${LEAN:-lean}" SignedRoster.lean > "$d/LEAN.log"
cmp LEAN.log "$d/LEAN.log"
if grep -E 'sorryAx|Lean.ofReduceBool' "$d/LEAN.log"; then exit 1;fi
cat "$d/LEAN.log"
