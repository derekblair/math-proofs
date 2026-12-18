#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q3-full; mkdir -p "$D"
exec 7>"$D/gather.lock";flock -n 7||exit 72
for t in 'check separators-lp' 'check-lattice lattice';do
 read -r mode ext <<<"$t"
 python3 audit-rank-six-mode-separation.py 14 tree/case-6-0.base k14-q3-generic-jobs.tsv "$mode" "k14-q3-mode-$ext.tsv"
done
declare -A certified
while read -r tag k q z h p a rest;do
 [[ $k == 14 && $q == 3 ]]
 certified["$p,$a,$z,$h"]=1
done < <(cat k14-q3-mode-separators-lp.tsv k14-q3-mode-lattice.tsv)
[[ ${#certified[@]} == 20 ]]
parts=(); m=0; missing=0; algebra=0; checked=0
while read -r q z h p a rest;do
 [[ $q == 3 ]]; ((m+=1))
 if ((z<64)); then
  f=k14-q3-generic-projected/p$p-a$a-z$z-h$h; pin="$f.pins"
 else
  [[ $z == 64 && $h == 0 ]]
  f=k14-q3-independent-transverse/p$p-a$a
  if [[ $p == 13 ]];then pin="$f.zero-orbit-expanded-pins";else pin="$f.reexpanded-pins";fi
 fi
 if [[ -s $f.opposite.log ]] && grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$f.opposite.log");then
  if [[ ${certified[$p,$a,$z,$h]+present} ]];then
   if grep -q '^pin ' "$pin"; then echo "unexpected pin in certified mode $f" >&2; exit 2; fi
  fi
  parts+=("$pin");((checked+=1))
 elif [[ ${certified[$p,$a,$z,$h]+present} ]];then
  printf 'algebra %s\n' "$f"; ((algebra+=1))
 else
  printf 'unsealed %s\n' "$f"; ((missing+=1))
 fi
done <k14-q3-generic-jobs.tsv
printf 'chart modes %s searched %s algebra-only %s unresolved %s\n' "$m" "$checked" "$algebra" "$missing"
[[ $m == 96 && $missing == 0 && $((checked+algebra)) == "$m" ]]
awk '/^pin /{print;n++}END{print "terminal 0 0 0 0 0",n,n}' "${parts[@]}" >"$D/residue-0.part"
mv "$D/residue-0.part" "$D/residue-0.tsv"
