#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
for i in 0 1 2 3 4; do
python3 /workspace/research/sched/memacct.py 2>/dev/null | tail -1
timeout 900 prlimit --as=6000000000 nice -n 10 ../venv/bin/python -c "
import json,typecp
F=json.load(open('bad5.json'))[$i]
r=typecp.run([tuple(e) for e in F],10,50,timeout=600,workers=4)
print($i,json.dumps(r),flush=True)"
done
