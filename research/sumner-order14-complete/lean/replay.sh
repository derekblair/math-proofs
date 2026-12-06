#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for f in MedianAllocation MedianGluing MedianFeedbackLocal MedianOrderCore; do
   "${LEAN:-lean}" -o "$tmp/$f.olean" "$f.lean"
done
