#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
for f in 8 9 10; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
for s in no-internal-high single-high-analytic five-low exception-path-one-high exception-path-high-high; do
  node "$s.js" "$scratch"
done | diff -u REPLAY.log -
echo "PASS support-28 (9,9,10) completion replay"
