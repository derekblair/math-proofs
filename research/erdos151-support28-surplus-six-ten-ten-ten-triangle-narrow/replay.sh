#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset STATUS MODES NOCOMPLETE COMPLETION_MODE SHARD
for f in 8 10; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
FAMILY=7 STATUS=444 DS=10,10,10 SHARD=0:4 node all-high.js "$scratch" | diff -u all-high-0-4.log -
FAMILY=7 STATUS=444 DS=10,10,10 SHARD=5:18 node all-high.js "$scratch" | diff -u all-high-5-18.log -
DS=10,10,10 node other-status.js "$scratch" | diff -u other-status.log -
node check.js
