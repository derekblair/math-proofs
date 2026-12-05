# exp06/satw_g12.py: satw on the g >= 1 orbits of orbits141.json directly (second method for g = 1, 2; the model is C_in-free,
# so g only enters through m). Restartable: skips indices already in OUT.
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from satw import solve
orb = json.load(open(sys.argv[1])); D = int(sys.argv[2]); out = sys.argv[3]; T = int(sys.argv[4])
done = {json.loads(l)['idx'] for l in open(out)} if os.path.exists(out) else set()
for i, o in enumerate(orb):
    if o['g'] == 0 or i in done: continue
    r = solve(o['GU_edges'], o['m'], D, T); r.update(idx=i, g=o['g'], F_id=o['F_id'], m=o['m'])
    open(out, 'a').write(json.dumps(r) + '\n'); print(i, o['g'], r['status'], r['iters'], r['cuts'], r['sec'], flush=True)
