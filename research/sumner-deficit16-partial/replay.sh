#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d "${TMPDIR:-/tmp}/sumner-def16-partial.XXXXXXXX")
trap 'rm -rf "$d"' EXIT INT HUP TERM
cd "$d"
node "$src/sumner-deficit16-partial-arithmetic.js" >partial-arithmetic.log
node "$src/sumner-deficit16-atlas-inventory.js" >atlas-inventory.log
node "$src/sumner-finite-bridge-inventories-through-gap-three.js" >finite.log
node "$src/sumner-deficit16-outward-weighted.js" 14 >outward.log
node "$src/outward-old.js" 11 >outward-old.log
node "$src/small-branch-atlas.js" >small-branch-atlas.log
for x in partial-arithmetic atlas-inventory finite outward outward-old small-branch-atlas; do cmp "$x.log" "$src/$x.log"; done
node "$src/reconcile.js" >reconcile.log
cmp reconcile.log "$src/reconcile.log"
cat reconcile.log
