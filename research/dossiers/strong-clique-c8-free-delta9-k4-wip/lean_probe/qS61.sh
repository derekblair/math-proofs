#!/bin/bash
# (6,1) E<=1 band: build K4D9S (Defs, Var, 121 tree modules, Graph) serially via devk.sh/c.sh (one Lean at a time; RESUME) (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
export RESUME=1
./devk.sh $(cat buildS61_list.txt) && echo "S61 ALL OK $(date)"
