#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
j=${1:?chart}; k=${2:?corrections}; w=${3:?weight}
h=${4:-0}; n=${5:-1}
grep -qx "$j $k $w" k10-12/local.jobs
f="k10-12/rep-11-7-$j.base"
p="k10-12/diagnostics/cube-cache-$j-$k-$h-of$n"
exec 9>"$p.lock"
flock -n 9
if [[ ! -f "$p.pins" ]];then
  (cat "$f"; ORBIT_MASKS=1 RIGHT_XOR_GATE=1 RIGHT_START_GATE=1 PHASE_PREFIX=1 bin/m31-orbit-mask 7 "$k" 12 "$h" "$n" <"$f" 2>"$p.local.err") |
    bin/orbits12wide 7 "$w" "$k" 12 11 >"$p.pins.inflight" 2>"$p.orbits.err"
  grep -q '^terminal sym ' "$p.orbits.err"
  mv "$p.pins.inflight" "$p.pins"
fi
for b in mean31-quotient mean31-cube-cached;do
 { time W14_TOTAL=12 "bin/$b" "$k" "$w" 7 0 1 "$f" <"$p.pins" >"$p.$b.out"; } 2>"$p.$b.err"
 grep -q '^terminal 12 0 rows ' "$p.$b.out"
done
cmp "$p.mean31-quotient.out" "$p.mean31-cube-cached.out"
printf 'terminal output exact; '
tail -1 "$p.mean31-cube-cached.out"
