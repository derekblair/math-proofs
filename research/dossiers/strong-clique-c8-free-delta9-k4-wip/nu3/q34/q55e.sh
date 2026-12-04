#!/bin/bash
# 55 family emission after emit6_3 (vector 171): copy R6/R7 modules in, emitdone 55, emitfam 55 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
while pgrep -f "emit6_3.py" >/dev/null; do sleep 30; done
[ -f t6_r6index_171.json ] || { echo "emit6_3 171 FAILED"; exit 1; }
cp t6_r6mods_171.txt b13_55_r6mods_171.txt; cp t6_r6index_171.json b13_55_r6index_171.json
R6PRE=$PWD/r6t nice -n 19 python3 emitdone.py 55 > emit_55b.log 2>&1 || { echo "emitdone 55 FAILED"; exit 1; }
cp 55_modules.txt 55_modules.base
nice -n 19 python3 emitfam.py 55 >> emit_55b.log 2>&1 || { echo "emitfam 55 FAILED"; exit 1; }
echo "55 emitted $(date)"
