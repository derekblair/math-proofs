#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
for f in 8 9; do
  node atlas27-subcube.js "$f" > "$scratch/ATLAS-$f.log"
  diff -u "ATLAS-$f.log" "$scratch/ATLAS-$f.log"
  node atlas27.js "$f" | diff -u "$scratch/ATLAS-$f.log" -
done
{
  node compare.js "$scratch" "$prior"
  node "$prior/overlap28.js" "$scratch/ATLAS-8.log" "$scratch/ATLAS-9.log"
} | diff -u REPLAY.log -
RARE_FIRST=1 node "$prior/overlap28.js" "$scratch/ATLAS-8.log" "$scratch/ATLAS-9.log" | diff -u <(tail -n +4 REPLAY.log) -
echo "Both exact atlas modes and both overlap orders agree."
