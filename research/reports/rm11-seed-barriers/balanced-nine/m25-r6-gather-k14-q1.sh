#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q1-full; mkdir -p "$D";S=k14-q1-signed-banks
exec 7>"$D/gather.lock";flock -n 7
B=tree/case-6-0.base; J=k14-q1-generic-jobs.tsv
L=k14-q1-mode-separators-lp.tsv;C=k14-q1-mode-lattice.tsv
python3 audit-rank-six-mode-separation.py 14 "$B" "$J" check "$L"
python3 audit-rank-six-mode-separation.py 14 "$B" "$J" check-lattice "$C"
declare -A closed
while read -r tag K q z h p a rest;do [[ $K == 14 && $q == 1 ]];closed["$p,$a,$z,$h"]=1;done < <(cat "$L" "$C")
[[ ${#closed[@]} == 14 ]]
raw=();orbits=();seen=0;checked=0;cert=0;missing=0
while read -r q z h p a rest;do
 [[ $q == 1 ]]; ((seen+=1))
 if [[ ${closed[$p,$a,$z,$h]+yes} ]];then ((cert+=1));continue;fi
 if ((z<64));then
  o=k14-q1-generic-projected/p$p-a$a-z$z-h$h
  pin=$o.pins; orb=$o.orbits; end=$o.opposite.log
 else
  [[ $z == 64 && $h == 0 ]];o=$S/p$p-a$a
  case "$p,$a" in
   5,0|7,0|7,1|9,1) pin=$o.post-expanded;orb=$o.post-orbits;end=$o.post-opposite.log;;
   5,1|9,0|11,0|11,1|13,0) pin=$o.joint-expanded;orb=$o.joint-orbits;end=$o.joint-opposite.log;;
   *) exit 2;;
  esac
 fi
 if [[ -f $pin && -f $orb && -s $end ]] && grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$end");then
  raw+=("$pin");orbits+=("$orb");((checked+=1))
 else
  printf 'unsealed %s p=%s a=%s\n' "$end" "$p" "$a";((missing+=1))
 fi
done <"$J"
printf 'chart modes %s searched %s via certificates %s unresolved %s\n' "$seen" "$checked" "$cert" "$missing"
[[ $seen == 145 && $checked == 131 && $cert == 14 && $missing == 0 ]]
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${raw[@]}" >"$D/residue-0.part"
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${orbits[@]}" >"$D/mode-orbits.part"
mv "$D/residue-0.part" "$D/residue-0.tsv";mv "$D/mode-orbits.part" "$D/mode-orbits.tsv"
