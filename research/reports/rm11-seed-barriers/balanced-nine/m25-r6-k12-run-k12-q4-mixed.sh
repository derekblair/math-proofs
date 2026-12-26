#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q4-mixed;mkdir -p "$d"
exec 7>"$d/lock";flock -n 7||exit 72
ulimit -v 2450000
sha256sum -c k12-phase-table.sha256
[[ $(sha256sum k12-q4-zero-atlas.tsv|cut -d ' ' -f1) == f704300a821cb037285006b600ce5a2e07d662e6d47a42501b6de50d451395b8 ]]
for ((i=1;i<=768;i+=64));do
 j=$((i+63));f="chunk-$i-$j.tsv"
 [[ -s k12-q4-batch/$f ]]
 if [[ ! -e $d/$f ]];then ln "k12-q4-batch/$f" "$d/$f";fi
done
export TIMEFORMAT='elapsed %3R user %3U system %3S'
for ((i=769;i<=3056;i+=512));do
 j=$((i+511));((j<=3056))||j=3056
 f="$d/chunk-$i-$j";[[ ! -s $f.tsv ]]||continue
 seq "$((i-1))" "$((j-1))" >"$f.ids"
 { time env RIGHT_PREPOST=1 ./K12QuotaFourStaticBanks tree/case-6-0.base k12-phase-table.bin k12-q4-zero-atlas.tsv "$f.ids" 0 4 >"$f.part"; } 2>"$f.stderr"
 cmp <(awk '/^case /{print $2}' "$f.part") "$f.ids"
 cmp <(awk '/^static-terminal /{print $2}' "$f.part") "$f.ids"
 awk -v n="$((j-i+1))" 'BEGIN{l=0} /^case /{if(l)exit 2;id=$2;l=1;pn=0;} /^pin /{if(!l)exit 3;pn++;} /^static-terminal /{if(!l||id!=$2||pn!=$6)exit 4;l=0;sum+=pn;} /^static-batch-terminal /{if(l||$2!=n||$3!=sum)exit 5;ok=1;} END{if(!ok)exit 6;print "pins",sum+0}' "$f.part" >"$f.summary.part"
 mv "$f.part" "$f.tsv";mv "$f.summary.part" "$f.summary"
 printf '%s ' "$f";cat "$f.summary";tail -1 "$f.stderr"
done
sha256sum -c k12-phase-table.sha256
Q4_BATCH_SOURCE="$d" bash run-k12-higher-final.sh 4
