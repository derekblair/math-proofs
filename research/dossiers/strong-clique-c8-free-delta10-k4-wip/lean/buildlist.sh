#!/bin/bash
# build modules listed in $1 (one per line, module names or paths) sequentially via c.sh; stop on first failure; log TSV
L=$2; : > $L
while read -r m; do [ -z "$m" ] && continue; m=${m%.lean}; m=${m//\//.}
  out=$(NEED=1000 ./c.sh $m 2>&1); rc=$(echo "$out" | sed -n 's/^rc=\([0-9]*\).*/\1/p'); h=$(echo "$out" | sed -n 's/VmHWM_MiB=//p')
  echo -e "$m\t$rc\t$h" >> $L; [ "$rc" = 0 ] && [ "${h:-0}" -le 1000 ] || { echo "$out" | tail -5 >> $L; exit 1; }
done < $1
