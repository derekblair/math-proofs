#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
for f in 8 9 11; do
 node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"
 if [[ "${DIRECT:-0}" = 1 ]]; then node "$prior/atlas28.js" "$f" | diff -u "$scratch/ATLAS-$f.log" -; fi
done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
node overlap911.js "$scratch/ATLAS-8.log" "$scratch/ATLAS-9.log" "$scratch/ATLAS-11.log" | diff -u REPLAY.log -
