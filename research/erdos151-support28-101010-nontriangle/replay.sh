#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname "$0")"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$PWD/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
unset STATUS MODES NOCOMPLETE
for f in 8 10; do node "$prior/atlas28-subcube.js" "$f" > "$scratch/ATLAS-$f.log"; done
(cd "$scratch"; sha256sum -c "$OLDPWD/ATLAS.sha256")
export scratch
printf '%s\n' '1:2' '1:3' '1:4' '3:' | xargs -P "${JOBS:-4}" -I '{}' bash -ec '
  f=${1%:*}; w=${1#*:};
  out=path.complete.log; if [[ $f = 1 ]]; then out="1-word$w.complete.log"; fi
  FAMILY="$f" STATUS="$w" DS=10,10,10 node control.js "$scratch" | diff -u "$out" -
' _ '{}'
node check.js
