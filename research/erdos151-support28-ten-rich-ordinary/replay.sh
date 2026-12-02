#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
prior="$here/../erdos151-order62-support28-surplus-bound"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
for name in atlas28.js atlas28-subcube.js; do
 node "$here/extract.js" "$prior/$name" > "$tmp/run.js"
 node "$tmp/run.js" 8 | diff -u "$here/RICH.log" -
done
node "$here/rich-cuts.js" "$here/RICH.log" | diff -u "$here/RICH-CUTS.log" -
