#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset STATUS MODES NOCOMPLETE
for f in 8 10; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
FAMILY=0 DS=10,10,10 node control.js "$scratch" | diff -u REPLAY.log -
echo "PASS support 28 surplus 6 independent degree-ten triple"
