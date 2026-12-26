#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q2-signed-banks; B=tree/case-6-0.base
o="$D/p7-a0"
./K14Q2P7Posting "$B" "$o.canonical-bank.tsv" >"$o.post-pins" 2>"$o.post-full.log"
bash seal-k14-q2-postings.sh 7 0
cp "$o.post-expanded" "$o.cpp-expanded";cp "$o.post-orbits" "$o.fast-orbits"
cp "$o.post-opposite.log" "$o.fast-opposite.log"
o="$D/p9-a2"
./K14Q2P9A2Posting "$B" "$o.canonical-bank.tsv" >"$o.post-pins" 2>"$o.post-full.log"
bash seal-k14-q2-postings.sh 9 2
o="$D/p9-a1"
for j in {0..3};do
 ./K14Q2P9A1Posting "$B" "$o.canonical-bank.tsv" "$j" 4 >"$o.post-$j.pins" 2>"$o.post-$j.log"
done
cat "$o".post-{0,1,2,3}.log | awk '/^shard /{n++;b+=$8;p+=$11}END{if(n!=4||b!=95548245||p!=6072)exit 2}'
cat "$o".post-{0,1,2,3}.pins >"$o.post-pins"
bash seal-k14-q2-postings.sh 9 1
