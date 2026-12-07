#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q4-batch;mkdir -p "$d"
exec 7>"$d/lock";flock -n 7||exit 72
sha256sum -c k12-phase-table.sha256
[[ $(sha256sum k12-q4-zero-atlas.tsv|cut -d ' ' -f1) == f704300a821cb037285006b600ce5a2e07d662e6d47a42501b6de50d451395b8 ]]
export PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1 CANONICAL_SHEAR=1 AUDITED_PHASE_TABLE=k12-phase-table.bin
export TIMEFORMAT='elapsed %3R user %3U system %3S'
end=${1:-3056}
[[ $end == 768 || $end == 3056 ]]
for ((i=1;i<=end;i+=64));do
 j=$((i+63));((j<=3056))||j=3056
 f="$d/chunk-$i-$j"
 [[ ! -s $f.tsv ]]||continue
 seq "$((i-1))" "$((j-1))" >"$f.ids"
 { time ./M25K12BatchZeros 4 tree/case-6-0.base k12-q4-zero-atlas.tsv "$f.ids" >"$f.part"; } 2>"$f.stderr"
 cmp <(awk '/^case /{print $2}' "$f.part") "$f.ids"
 grep -qx "batch-terminal $((j-i+1))" <(tail -1 "$f.part")
 awk '/^case /{if(on)exit 2;on=1;n=0;} /^pin /{if(!on)exit 3;n++;} /^terminal /{if(!on||$8!=n)exit 4;on=0;p+=n;} END{if(on)exit 5;print "pins",p+0}' "$f.part" >"$f.summary.part"
 mv "$f.part" "$f.tsv";mv "$f.summary.part" "$f.summary"
 printf '%s ' "$f";cat "$f.summary";tail -1 "$f.stderr"
done
sha256sum -c k12-phase-table.sha256
