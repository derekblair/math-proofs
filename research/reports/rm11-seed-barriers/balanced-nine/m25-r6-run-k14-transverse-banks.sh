#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q0-transverse;mkdir -p "$D"
exec 7>"$D/bank.lock";flock -n 7||exit 72
B=tree/case-6-0.base
for p in 3 5 7 9 11;do
 if ((p<=7));then a=1;else a=0;fi
 f="$D/p$p"
 if [[ ! -s $f.bank.log ]];then
  ./K14TransverseSmallBank "$p" "$a" <"$B" >"$f.bank.part" 2>"$f.bank.log.part"
  mv "$f.bank.part" "$f.bank.tsv";mv "$f.bank.log.part" "$f.bank.log"
 fi
done
f="$D/p7-other"
if [[ ! -s $f.bank.log ]];then
 ./K14TransverseSmallBank 7 0 <"$B" >"$f.bank.part" 2>"$f.bank.log.part"
 mv "$f.bank.part" "$f.bank.tsv";mv "$f.bank.log.part" "$f.bank.log"
fi
for p in 3 5 7 9 11;do
 f="$D/p$p";gen="$f.bank.tsv";a=0
 if [[ $p == 7 ]] && (( $(wc -l <"$D/p7-other.bank.tsv") < $(wc -l <"$D/p7.bank.tsv") ));then gen="$D/p7-other.bank.tsv"
 elif ((p<=7));then a=1;fi
 if [[ ! -s $f.orbit.tsv ]];then
  cat "$B" "$gen"|./TransverseVOrbits-clean 6 82 14 18 8 >"$f.orbit.part" 2>"$f.orbit.log"
  mv "$f.orbit.part" "$f.orbit.tsv";printf '%s\n' "$a" >"$f.active"
 fi
done
./AuditK14TransverseBanks "$B" k12-q0-mod16/linear-group.txt "$D" |tee "$D/independent-banks.log"
