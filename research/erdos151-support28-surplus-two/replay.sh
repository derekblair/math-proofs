#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
for f in 8 9; do
  node atlas28-subcube.js "$f" > "$scratch/ATLAS-$f.log"
  diff -u "ATLAS-$f.log" "$scratch/ATLAS-$f.log"
  node atlas28.js "$f" | diff -u "$scratch/ATLAS-$f.log" -
done
node overlap28.js "$scratch/ATLAS-8.log" "$scratch/ATLAS-9.log" | diff -u REPLAY.log -
RARE_FIRST=1 node overlap28.js "$scratch/ATLAS-8.log" "$scratch/ATLAS-9.log" | diff -u REPLAY.log -
echo "Both exact atlas modes and both exact correspondence orders agree."
