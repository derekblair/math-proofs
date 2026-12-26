#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q2-signed-banks;B=tree/case-6-0.base;G=k12-q0-mod16/linear-group.txt
mkdir -p "$D"
while read -r q z h p a rest;do
 ((z==64))||continue
 o="$D/p$p-a$a"
 ./RankSixTransverseSignedBank 14 2 "$p" "$a" "$B" >"$o.bank.tsv" 2>"$o.bank.log"
 python3 rank-six-transverse-bank-orbits.py reduce "$B" "$G" "$o.bank.tsv" /dev/null "$o.canonical-bank.tsv" >"$o.coverage.log"
 if ((p!=7));then python3 transverse-joint-zero-orbit-plans.py "$B" "$G" "$o.canonical-bank.tsv" "$a" "$o.joint-plan.tsv";fi
done <k14-q2-generic-jobs.tsv
o="$D/p13-a1"
./RankSixTransverseConstrainedOrbit 14 2 13 1 0 "$B" "$o.joint-plan.tsv" >"$o.joint-pins" 2>"$o.joint.log"
bash run-k14-q2-joint-branches.sh '13 1'
cp "$o.joint-expanded" "$o.expanded-pins";cp "$o.joint-orbits" "$o.orbits"
cp "$o.joint-opposite.log" "$o.opposite.log"
