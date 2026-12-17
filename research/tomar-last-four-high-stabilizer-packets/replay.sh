#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in 3 4; do node replay-all.js --packet="$p" >"$tmp/PACKET$p.log"; done
for p in 5 6; do node replay-cache.js --packet="$p" >"$tmp/PACKET$p.log"; done
(cd "$tmp"; sha256sum -c "$here/TRANSCRIPTS.sha256")
for p in 3 4 5 6; do
    node replay-all.js --packet="$p" --skip-literal --independent-absent >"$tmp/PACKET$p.log"
done
(cd "$tmp"; sha256sum -c "$here/TRANSCRIPTS.sha256")
"${LEAN:-lean}" RemainingTotals.lean | diff -u LEAN.log -
