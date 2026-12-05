#!/bin/bash
# bldb3b: as bldb3.sh but judges success by devk.sh's exit status (devk output is truncated; native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while read m; do
  [ -z "$m" ] && continue
  grep -q "^rc=0 $m\$" bldb3.done 2>/dev/null && continue
  out=$(./devk.sh $m 2>&1); st=$?
  echo "$(date +%H:%M:%S) $(echo "$out" | grep -E '^(rc=|VmHWM)' | tr '\n' ' ') st=$st $m"
  if [ $st -eq 0 ]; then echo "rc=0 $m" >> bldb3.done; else echo "$out" | grep -v warning | grep -A6 error | head -60; echo "B3 FAIL $m"; exit 1; fi
done < "$1"
echo "B3 LIST DONE $1 $(date)"
