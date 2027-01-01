#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset STATUS MODES NOCOMPLETE
for f in 8 9; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$here/ATLAS.sha256")
families=(single p3 twoIndependent star triangle p4 c4 paw diamond)
export here scratch
printf '%s\n' "${families[@]}" | xargs -P "${JOBS:-3}" -I '{}' bash -ec 'FAMILY="$1" node "$here/control.js" "$scratch" > "$scratch/$1.log"; diff -u "$here/expected/$1.log" "$scratch/$1.log"' _ '{}'
for f in "${families[@]}"; do cat "$scratch/$f.log"; done | CHECK_REPLAY=1 node roster.js
echo "PASS support-28 four degree-nine exceptional vertices"
