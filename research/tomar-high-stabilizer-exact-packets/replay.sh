#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
for pass in main independent; do
  flags=()
  if [[ $pass = independent ]]; then flags+=(--skip-literal --independent-absent); fi
  node auditfull.js "${flags[@]}" >"$T/FRONTIER.log"
  for p in 1 2; do node unified.js --packet="$p" "${flags[@]}" >"$T/PACKET$p.log"; done
  (cd "$T"; sha256sum -c "$here/TRANSCRIPTS.sha256")
done
node auditfull.js --diagnostic | diff -u DIAGNOSTIC.log -
"${LEAN:-lean}" InteriorSupport.lean | diff -u LEAN.log -
