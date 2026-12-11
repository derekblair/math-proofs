#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q3-independent-transverse; mkdir -p "$D"
B=tree/case-6-0.base; G=k12-q0-mod16/linear-group.txt
python3 audit-k14-q3-transverse-small-bank.py "$B" "$D"
for x in '11 0' '11 1' '13 2';do
 read -r p a <<<"$x"; f="$D/p$p-a$a"
 python3 k14-q3-transverse-bank-orbits.py reduce "$B" "$G" "$f-independent-bank.tsv" /dev/null "$f-canonical-bank.tsv"
 if [[ $p == 13 ]];then
  python3 audit-k14-q3-active-zeros-orbits.py "$B" "$G" "$f-active-zero-orbits.tsv"
  ./K14Q3TransverseZeroOrbits "$p" "$a" "$B" "$f-canonical-bank.tsv" "$f-active-zero-orbits.tsv" >"$f.zero-orbit-pins" 2>"$f.zero-orbit.log"
  python3 k14-q3-transverse-bank-orbits.py expand "$B" "$G" "$f-independent-bank.tsv" "$f.zero-orbit-pins" "$f.zero-orbit-expanded-pins"
 else
  ./K14Q3TransverseIndependent "$p" "$a" "$B" "$f-canonical-bank.tsv" >"$f.canonical-pins" 2>"$f.canonical.log"
  python3 k14-q3-transverse-bank-orbits.py expand "$B" "$G" "$f-independent-bank.tsv" "$f.canonical-pins" "$f.reexpanded-pins"
 fi
done
bash run-k14-q3-independent-transverse-opposite.sh
