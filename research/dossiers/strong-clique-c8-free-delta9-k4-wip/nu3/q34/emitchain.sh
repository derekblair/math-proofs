#!/bin/bash
# emit (3,4) survivor families (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
for f in 8s 7s 55 73 9a; do nice -n 19 python3 emitdone.py $f > emit_$f.log 2>&1 || echo "FAIL $f" >> emit_fail.log; done
