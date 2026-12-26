#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-gate-controls;mkdir -p "$d"
exec 7>"$d/shear.lock";flock -n 7 || exit 72
ulimit -v 2500000
export TIMEFORMAT='elapsed %3R user %3U system %3S'
for q in "$@";do
 o="$d/q$q.shear"
 [[ ! -s $o.compare ]] || continue
 python3 audit-k12-shear-subset.py "k12-q$q-pilot/residue-0.tsv" >"$o.expected" 2>"$o.expected-count"
 { time env PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1 CANONICAL_SHEAR=1 \
 ./M25SmallCountShearGates 6 12 18 0 128 "$((1<<q))" <tree/case-6-0.base >"$o.part"; } 2>"$o.stderr"
 cmp <(head -n -1 "$o.part") "$o.expected"
 grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$o.part")
 mv "$o.part" "$o.tsv"
 { echo "independent same-residue affine shear filter: q=$q";cat "$o.expected-count"; tail -1 "$o.tsv";cat "$o.stderr"; }|tee "$o.compare"
done
