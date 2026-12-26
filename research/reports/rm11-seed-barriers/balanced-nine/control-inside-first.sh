#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
j=${1:?chart}; k=${2:?corrections}; w=${3:?weight}; d=${4:-k10-12}
F="$d/rep-11-7-$j.base"
A=k10-12/diagnostics/inside-first-control-$j-$k
for m in original reordered;do
 extra=(env RIGHT_XOR_GATE=1 RIGHT_START_GATE=1 PHASE_PREFIX=1)
 if [[ "$m" = reordered ]];then extra+=(INSIDE_FIRST=1);fi
 (cat "$F"; { time "${extra[@]}" bin/m31-inside-first 7 "$k" 12 0 1 <"$F"; } 2>"$A-$m.search.log") |
   KEY_ONLY=1 bin/orbit-keys 7 "$w" "$k" 12 11 2>"$A-$m.orbits.log" |
   LC_ALL=C sort >"$A-$m.keys"
 grep -q '^terminal sym ' "$A-$m.orbits.log"
done
cmp "$A-original.keys" "$A-reordered.keys"
printf 'terminal canonical pin sets agree: %s keys\n' "$(wc -l <"$A-original.keys")"
