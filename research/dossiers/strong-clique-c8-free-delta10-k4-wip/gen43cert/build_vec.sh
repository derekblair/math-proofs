#!/bin/bash
# Build one emitted gen43 certificate vector (Ctx, parts, Main) through lean/c.sh; retry a module up to 3 times on the
# environmental "INTERNAL PANIC: out of memory" (see lean/notes/overcap.log). native, Neon review pending.
N=$1; D=${N//.//}; L=/workspace/research/STRC6/k4d10/lean; cd $L
np=$(ls src/K4D10G/$D/Part*.lean | wc -l)
nr=$(ls src/K4D10G/$D/PtR*.lean | wc -l)
for m in $(for i in $(seq 0 $((nr-1))); do echo K4D10G.$N.PtR$i; done) K4D10G.$N.Up K4D10G.$N.Ctx $(for i in $(seq 0 $((np-1))); do echo K4D10G.$N.Part$i; done) K4D10G.$N.Main; do
  f=${m//.//}; [ /tmp/K4D10/olean/$f.olean -nt src/$f.lean ] && { echo "skip $m"; continue; }
  for t in 1 2 3; do o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); echo "$o" | rg -q "PANIC" || break; echo "PANIC retry $m"; done
  r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | rg -v "warning|linter" | tail -15; echo "FAILED $m"; exit 1; }
done
echo VEC_DONE $N
