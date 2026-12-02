#!/bin/bash
# Independent second-solver check (Exact, cutting planes) of all 13 (7,0) residues; one job at a time, gate-checked.
cd /workspace/research/STRC6/k4d10/search; : > exact70.out
for i in $(seq 0 12); do
  while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; sleep 30; done
  ../venv/bin/python - $i <<'PY' > /tmp/K4D10/spec70.json
import json,sys; B=json.load(open('bad13.json')); F,n=B[int(sys.argv[1])]; print(json.dumps({'mod':'typecp','F':F,'nmin':n,'out':'/tmp/K4D10/r70_%s.pb'%sys.argv[1]}))
PY
  prlimit --as=4000000000 nice -n 12 ../venv/bin/python relaxexport.py "$(cat /tmp/K4D10/spec70.json)" > /dev/null
  echo "$i $(prlimit --as=6000000000 nice -n 12 timeout 900 ../venv/bin/python relaxpb.py /tmp/K4D10/r70_$i.pb - 800 2>&1 | tail -1)" >> exact70.out
  rm -f /tmp/K4D10/r70_$i.pb
done
echo DONE >> exact70.out
