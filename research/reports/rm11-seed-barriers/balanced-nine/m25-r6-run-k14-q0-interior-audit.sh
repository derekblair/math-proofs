#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q0-interior
mkdir -p "$D"
exec 7>"$D/lock";flock -n 7||exit 72
seen=();n=0
while read -r z h p z0 h0 p0 count;do
 ((z<64))||continue
 f=k14-q0-projected/p$p-z$z-h$h
 [[ -s $f.opposite.log ]];grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$f.opposite.log")
 seen+=("$f.pins");((n++))||true
done <k14-q0-jobs.tsv
[[ $n == 86 ]]
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${seen[@]}" >"$D/residue-0.part"
mv "$D/residue-0.part" "$D/residue-0.tsv"
OPENBLAS_NUM_THREADS=1 python3 audit-k14-residue.py tree/case-6-0.base "$D" 1 0 14 >"$D/direct-audit.part"
mv "$D/direct-audit.part" "$D/direct-audit.log";cat "$D/direct-audit.log"
{ cat tree/case-6-0.base;cat "$D/residue-0.tsv"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$D/orbit.pins.part" 2>"$D/orbit.log.part"
mv "$D/orbit.pins.part" "$D/orbit.pins";mv "$D/orbit.log.part" "$D/orbit.log";cat "$D/orbit.log"
n=$(awk 'END{print NR-1}' "$D/residue-0.tsv")
./AuditK14SignedOrbitCoverage tree/case-6-0.base k12-q0-mod16/linear-group.txt "$D/orbit.pins" "$n" 0 <"$D/residue-0.tsv" |tee "$D/independent-orbit.log"
