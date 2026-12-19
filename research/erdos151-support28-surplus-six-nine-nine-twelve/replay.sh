#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset DS STATUS MODES NOCOMPLETE
for f in 8 9 12; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
families=(empty same different pathHighCenter pathLowCenter triangle)
export here scratch
printf '%s\n' "${families[@]}" | xargs -P "${JOBS:-3}" -I '{}' bash -ec 'FAMILY="$1" node "$here/control.js" "$scratch" > "$scratch/$1.log"; diff -u "$here/expected/$1.log" "$scratch/$1.log"' _ '{}'
for f in "${families[@]}"; do cat "$scratch/$f.log"; done | node roster.js
echo "PASS support 28 surplus 6 degree 9,9,12 triple"
