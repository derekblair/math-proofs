# INDEP0AB: reproduction (NOT independent) of exp06/satw.py on a random sample of orbits; imports satw read-only.
import json, sys
sys.path.insert(0, '/workspace/research/STRC6/k4d9/exp06')
from satw import solve
for o in json.load(open(sys.argv[1])):
    r = solve(o['GU_edges'], o['m'], 9, float(sys.argv[2]))
    print(json.dumps(dict(orig_idx=o['orig_idx'], g=o['g'], status=r['status'], iters=r['iters'], cuts=r['cuts'], sec=r['sec'])), flush=True)
