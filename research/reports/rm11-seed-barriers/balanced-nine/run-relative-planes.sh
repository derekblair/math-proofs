#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec 9>relative-planes/run.lock;flock -n 9
awk '$1=="plane" && $NF!=3 {print $2,$3}' rank6-relative-plane-orbits.log |
xargs -P2 -n2 bash -e -o pipefail -c '
 j=$1;k=$2
 d=relative-planes/$j-$k
 if test -s "$d.out"; then grep -q "^independently capacity-filtered controls " "$d.out"; exit; fi
 DUMP=1 ./relative-plane-dump "$j" "$k" >"$d.candidates.part"
 mv "$d.candidates.part" "$d.candidates"
 ./relative-plane-lift "$d.candidates" >"$d.part"
 grep -q "final 0/0$" "$d.part"
 mv "$d.part" "$d.out"' _
