#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k16-q0-interior;mkdir -p "$D"
exec 7>"$D/lock";flock -n 7||exit 72
parts=()
while read -r z h p z0 h0 p0 count;do
 ((z<64))||continue
 f=k16-q0-projected/p$p-z$z-h$h
 [[ -s $f.opposite.log ]];grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$f.opposite.log")
 parts+=("$f.pins")
done <k16-q0-jobs.tsv
[[ ${#parts[@]} == 77 ]]
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${parts[@]}" >"$D/residue-0.part"
mv "$D/residue-0.part" "$D/residue-0.tsv"
