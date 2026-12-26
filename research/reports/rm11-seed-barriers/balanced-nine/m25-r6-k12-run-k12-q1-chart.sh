#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ -s k12-gate-controls/q1.compare ]] || { echo 'q1 exact comparison incomplete' >&2;exit 70; }
d=k12-q1-mod16;mkdir -p "$d"
exec 7>"$d/lock";flock -n 7 || exit 72
ulimit -v 2500000
export PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1
for ((i=0;i<16;i++));do
 out="$d/residue-$i"
 [[ ! -s $out.tsv ]] || continue
 export TIMEFORMAT='elapsed %3R user %3U system %3S'
 { time ./M25SmallCountExactGates 6 12 18 "$i" 16 2 <tree/case-6-0.base >"$out.part"; } 2>"$out.stderr"
 grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$out.part")
 mv "$out.part" "$out.tsv"; tail -1 "$out.tsv"
done
