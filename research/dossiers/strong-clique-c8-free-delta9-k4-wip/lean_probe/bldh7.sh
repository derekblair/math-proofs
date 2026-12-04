#!/bin/bash
# bldh7: build the K4D9H7 modules listed in $1 in order via devk.sh (gated, flock); stop at first failure (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while read m; do
  [ -z "$m" ] && continue
  grep -q "^rc=0 $m\$" bldh7.done 2>/dev/null && continue
  out=$(./devk.sh $m 2>&1); echo "$(date +%H:%M:%S) $(echo "$out" | grep -E '^(rc=|VmHWM)' | tr '\n' ' ')"
  if echo "$out" | grep -q "^rc=0"; then echo "rc=0 $m" >> bldh7.done; else echo "$out" | head -60; echo "H7 FAIL $m"; exit 1; fi
done < "$1"
echo "H7 LIST DONE $1 $(date)"
