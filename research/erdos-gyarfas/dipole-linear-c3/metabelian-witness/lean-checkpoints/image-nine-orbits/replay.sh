#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LEANC=${LEAN_BIN:-lean}
case "$LEANC" in /*) ;; *) LEANC=$(command -v "$LEANC");; esac
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp "$SRC"/{Data,Orbits,Coverage,Linear,Model,Canonical,ActionLaws}.lean "$T"
cp "$SRC"/{generate,check-published}.py "$T"
cd "$T"
cp Data.lean Data.pinned
PYTHONDONTWRITEBYTECODE=1 python3 check-published.py
cmp Data.lean Data.pinned
export LEAN_PATH="$T"
"$LEANC" --version
for stem in Data Orbits Coverage Linear ActionLaws Model Canonical; do
  printf 'CHECK %s\n' "$stem"
  "$LEANC" -o "$stem.olean" "$stem.lean"
done
echo PASS
