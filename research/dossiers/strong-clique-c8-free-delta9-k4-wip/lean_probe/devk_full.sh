#!/bin/bash
# ad-hoc gated compile of K4D9 modules (one Lean at a time via c.sh flock; memacct gate inside c.sh). Usage: devk.sh Mod1 Mod2 ...
P=/workspace/research/STRC6/k4d9/lean_probe
for m in "$@"; do
  out=$(NEED=1000 SETUP=1 SRC=$P/src ODIR=/workspace/research/STRC6/k4d9_olean /workspace/research/STRC6/k4d10/lean/c.sh $m 2>&1)
  echo "$out" | rg -v "^gate eff" | head -400
  echo "$out" | rg -q "^rc=0" || exit 1
done
