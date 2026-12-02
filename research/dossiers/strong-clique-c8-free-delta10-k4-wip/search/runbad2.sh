#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
for i in "$@"; do
python3 /workspace/research/sched/memacct.py 2>/dev/null | tail -1
timeout 2000 prlimit --as=6000000000 nice -n 10 ../venv/bin/python -c "
import json,typecp
F,n=json.load(open('bad13.json'))[$i]
r=typecp.run([tuple(e) for e in F],10,50,nmin=n,timeout=1500,workers=6)
print($i,n,json.dumps(r),flush=True)"
done
