#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k16-q0-transverse;mkdir -p "$D"
exec 8>"$D/bank.lock";flock -n 8||exit 72
B=tree/case-6-0.base
for p in 7 9 11 13;do
 if ((p==7));then a=1;else a=0;fi
 f="$D/p$p"
 if [[ ! -s $f.bank.log ]];then
  ./K16TransverseSmallBank "$p" "$a" <"$B" >"$f.bank.part" 2>"$f.bank.log.part"
  mv "$f.bank.part" "$f.bank.tsv";mv "$f.bank.log.part" "$f.bank.log"
 fi
 if [[ ! -s $f.orbit.tsv ]];then
  cat "$B" "$f.bank.tsv"|./TransverseVOrbits-clean 6 82 16 18 8 >"$f.orbit.part" 2>"$f.orbit.log"
  mv "$f.orbit.part" "$f.orbit.tsv";printf '%s\n' "$a" >"$f.active"
 fi
 cat "$f.bank.log" "$f.orbit.log"
done
