#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q4-full;mkdir -p "$D"
exec 7>"$D/gather.lock";flock -n 7||exit 72
parts=();certified=0
while read -r q z h p a q0 z0 h0 p0 a0 count;do
 [[ $q == 4 && $z -lt 64 ]]
 if ((p==14&&a==4&&z==61&&h==0));then
  python3 audit-k14-q4-last-mode.py tree/case-6-0.base >"$D/last-mode-proof.log"
  ((certified+=1)); continue
 fi
 f=k14-q4-generic-projected/p$p-a$a-z$z-h$h
 [[ -s $f.opposite.log ]];grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$f.opposite.log")
 parts+=("$f.pins")
done <k14-q4-generic-jobs.tsv
[[ ${#parts[@]} == 45 && $certified == 1 ]]
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${parts[@]}" >"$D/residue-0.part"
mv "$D/residue-0.part" "$D/residue-0.tsv"
