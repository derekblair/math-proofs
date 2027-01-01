#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"; sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
tmp=$(mktemp -d);trap 'rm -rf -- "$tmp"' EXIT
node "$prior/atlas28-subcube.js" 10 > "$tmp/ATLAS-10.log"
(cd "$tmp";sha256sum -c "$here/ATLAS.sha256")
node control.js "$tmp/ATLAS-10.log" | diff -u REPLAY.log -
echo 'PASS five-vertex reciprocal cycle extension'
