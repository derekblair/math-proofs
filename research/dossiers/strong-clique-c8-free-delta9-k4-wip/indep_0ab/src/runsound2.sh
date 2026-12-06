#!/bin/bash
# INDEP0AB: remaining mass soundness batches after box replacement (each batch appends one JSON line)
cd /workspace/research/STRC6/k4d9/indep_0ab/src
OUT=../run/sound_mass2.jsonl
PWW=0.97 timeout 1200 python3 sound70.py A 103 20000 9 >> $OUT
VENN2=1 timeout 1200 python3 sound70.py C 103 20000 9 >> $OUT
PWW=0 timeout 1200 python3 sound70.py A 201 20000 10 >> $OUT
PWW=0.97 timeout 1200 python3 sound70.py A 201 20000 10 >> $OUT
timeout 1200 python3 sound70.py C 201 20000 10 >> $OUT
VENN2=1 timeout 1200 python3 sound70.py C 201 20000 10 >> $OUT
timeout 900 python3 sound70.py B 7 15 9 >> $OUT
timeout 900 python3 sound70.py B 8 15 10 >> $OUT
