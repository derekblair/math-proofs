#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q1-signed-banks;B=tree/case-6-0.base;G=k12-q0-mod16/linear-group.txt
mkdir -p "$D"
while read -r q z h p a rest;do
 ((z==64))||continue
 o="$D/p$p-a$a"
 ./RankSixTransverseSignedBank 14 1 "$p" "$a" "$B" >"$o.bank.tsv" 2>"$o.bank.log"
 python3 rank-six-transverse-bank-orbits-fast.py reduce "$B" "$G" "$o.bank.tsv" /dev/null "$o.canonical-bank.tsv" >"$o.coverage.log"
done <k14-q1-generic-jobs.tsv
