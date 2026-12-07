#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=k12-gate-controls;mkdir -p "$out"
exec 7>"$out/q2.lock";flock -n 7 || exit 72
u="$out/q2.gates"
ulimit -v 2500000
if [[ ! -s $u.tsv ]];then
 export TIMEFORMAT='elapsed %3R user %3U system %3S'
 { time env PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 AUDIT_PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1 \
   ./M25SmallCountExactGates 6 12 18 0 128 4 <tree/case-6-0.base >"$u.part"; } 2>"$u.stderr"
 grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$u.part")
 cmp <(head -n -1 "$u.part") <(head -n -1 k12-q2-pilot/residue-0.tsv)
 cmp <(tail -1 "$u.part"|cut -d ' ' -f5-) <(tail -1 k12-q2-pilot/residue-0.tsv|cut -d ' ' -f5-)
 mv "$u.part" "$u.tsv"
fi
{ tail -1 "$u.tsv";cat "$u.stderr"; }|tee "$u.compare"
