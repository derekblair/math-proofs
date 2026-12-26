#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q6-moment-dp;mkdir -p "$d"
exec 9>"$d/lock";flock -n 9||exit 72
atlas=k12-q6-zero-atlas.tsv
[[ $(sha256sum "$atlas"|cut -d ' ' -f1) == f9121f2e0c063cca44e93fb64c8848dcde25a2fa0a3a40bcc04e29cc2d9a58d9 ]]
limit=167727;end=${1:-$limit}
for ((i=0;i<end;i+=4096));do
 j=$((i+4096));if ((j>limit));then j=$limit;fi
 f="$d/range-$i-$j"
 [[ ! -s $f.tsv ]] || continue
 DP_LIMIT=4000 PRINT_MODES=1 ./K12DirectionalMomentDP 6 tree/case-6-0.base "$atlas" "$i" "$j" >"$f.part" 2>"$f.log.part"
 grep -q "^quota 6 rays 4 charts $((j-i)) modes " "$f.log.part"
 [[ $(grep -Ec '^excluded |^live ' "$f.part") == "$((j-i))" ]]
 mv "$f.part" "$f.tsv";mv "$f.log.part" "$f.log"
 cat "$f.log"
done
