#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q5-static;mkdir -p "$d"
exec 7>"$d/lock";flock -n 7||exit 72
sha256sum -c k12-phase-table.sha256
[[ $(sha256sum k12-q5-zero-atlas.tsv|cut -d ' ' -f1) == c94cd5cfa9a41a7d5fc7abd71ddadb07bc16813509d0ac22d6a46ed7ad90ab9e ]]
export TIMEFORMAT='elapsed %3R user %3U system %3S'
for ((i=0;i<22752;i+=1024));do
 j=$((i+1024));((j<=22752))||j=22752
 f="$d/chunk-$i-$j"
 [[ ! -s $f.tsv ]]||continue
 seq "$i" "$((j-1))" >"$f.ids"
 { time env RIGHT_PREPOST=1 ./K12HighQuotaRightPosting tree/case-6-0.base k12-phase-table.bin k12-q5-zero-atlas.tsv "$f.ids" 0 5 >"$f.part"; } 2>"$f.stderr"
 cmp <(awk '/^case /{print $2}' "$f.part") "$f.ids"
 cmp <(awk '/^static-terminal /{print $2}' "$f.part") "$f.ids"
 awk -v n="$((j-i))" 'BEGIN{l=0} /^case /{if(l)exit 2;id=$2;l=1;pn=0;} /^pin /{if(!l)exit 3;pn++;} /^static-terminal /{if(!l||id!=$2||pn!=$6)exit 4;l=0;sum+=pn;} /^static-batch-terminal /{if(l||$2!=n||$3!=sum)exit 5;ok=1;} END{if(!ok)exit 6;print "pins",sum+0}' "$f.part" >"$f.summary.part"
 mv "$f.part" "$f.tsv";mv "$f.summary.part" "$f.summary"
 printf '%s ' "$f";cat "$f.summary";tail -1 "$f.stderr"
done
sha256sum -c k12-phase-table.sha256
