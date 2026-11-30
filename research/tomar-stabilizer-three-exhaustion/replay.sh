#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for mode in original independent; do
 args=()
 if [[ $mode = independent ]]; then args+=(--skip-literal --independent-absent); fi
 node affine3.js --max=22 "${args[@]}" >"$tmp/C22.log"
 node affine3.js --min=48 --max=152 "${args[@]}" >"$tmp/C152.log"
 node affine3.js --min=1168 --max=1168 "${args[@]}" >"$tmp/C1168.log"
 (cd "$tmp";sha256sum -c "$here/TRANSCRIPTS.sha256")
done
"${LEAN:-lean}" StratumTotals.lean |diff -u LEAN.log -
