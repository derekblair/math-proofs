#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
node "$research/tomar-triangle-zero-orbits/verify.js" --emit-representatives > "$t/MASTER.log"
printf '%s  %s\n' dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9 "$t/MASTER.log" | sha256sum -c -
sed -n '573p' "$t/MASTER.log"|cmp - SEED.jsonl
export TOMAR_SOLVER="${TOMAR_SOLVER:-$research/tomar-triangle-coupled-partial-spreads/solver.js}"
export TOMAR_ORBIT_ROOT="${TOMAR_ORBIT_ROOT:-$research/tomar-triangle-rank572-first-parallel-orbits}"
export TOMAR_ORBIT_FIBRE="$TOMAR_ORBIT_ROOT/orbit-fibre.js"
python3 - "$TOMAR_ORBIT_ROOT/ORBITS.log" <<'PY2'
import json,sys
from pathlib import Path
z=json.loads(Path(sys.argv[1]).read_text());o=z['smallest'];assert z['classes']==576 and len(o)==8
assert z['orbitSHA']=='0b1e4761afd79d311b6511e29868685a8afaceebb506b45442672f018eec3224'
for k in [1,2,4,5,6,7]:assert json.loads(Path(f'P{k}.json').read_text())==o[k]
PY2
printf '%s  %s\n' 55925abfec5338ad95bcac10ab00948048d6f91e02699d68c49d75d832986071 "$TOMAR_SOLVER" | sha256sum -c -
export TOMAR_MAX_SUPPORT_NODES=12000000
for k in 1 2 4 7;do
 case "$k" in 1|4) p=0; sum=GUARDED;; *) p=1; sum=PAIRED;; esac
 TOMAR_PAIR="$p" TOMAR_EXTERIORS="$t/EXT$k.log" node full-fibre.js SEED.jsonl 4200000 "P$k.json" | cmp - "$sum$k.log"
 python3 enumerate-audit.py SEED.jsonl "$sum$k.log" "P$k.json" "$t/EXT$k.log" | cmp - "ENUM$k.log"
 node independent-side.js SEED.jsonl "$t/EXT$k.log" | cmp - "SIDE$k.log"
done
for k in 5 6; do
 node "$TOMAR_ORBIT_FIBRE" SEED.jsonl 3500000 "P$k.json" | cmp - "SCOUT$k.log"
 python3 abstract-audit.py SEED.jsonl "SCOUT$k.log" "P$k.json" | cmp - "ABSTRACT-$k.log"
done
echo 'rank572 size-two orbit batch replay passed'
