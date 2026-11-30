#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256 >/dev/null
sed 's/if(chart.automorphism===3 || chart.automorphism===4)/if(true)/'  "$research/tomar-stabilizer-master-inventory/inventory.js" > "$t/full-master.js"
node "$t/full-master.js" > "$t/FULL-MASTER.log"
for h in 2 4; do
 case $h in 2) dn=two; n=62643;; 4) dn=four; n=12435;; esac
 mkdir "$t/s$h"
 (cd "$research/tomar-stabilizer-$dn-exhaustion"
 TOMAR_FAST_GRIDS=1 node "manifest-s$h.js" 0 "$n" > "$t/s$h/FULL.manifest")
done
python3 "$here/join.py" "$research" "$t" > "$t/JOIN.log"
cmp "$t/JOIN.log" JOIN.log
cat JOIN.log
