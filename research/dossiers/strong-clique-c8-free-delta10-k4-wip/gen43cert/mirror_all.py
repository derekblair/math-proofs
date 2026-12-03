# Cross-check: the Check43b Python mirror (ctx.py) closes every (4,3) vector that gen43.py closes (all 261: star + non-star),
# and certificate stats for scaling (native, Neon review pending).
import json, sys, os, types
# cells43.py imports ortools for unrelated CP-SAT code; stub it (only Qs/QD are needed here)
for n in ('ortools','ortools.sat','ortools.sat.python','ortools.sat.python.cp_model'): sys.modules[n]=types.ModuleType(n)
sys.modules['ortools.sat.python'].cp_model=sys.modules['ortools.sat.python.cp_model']
sys.path.insert(0, '.'); here = os.getcwd(); os.chdir('../search')
import gen43
os.chdir(here)
from ctx import Ctx
from gencert import tree
r = json.load(open('../search/ext43.json'))
tot = ok = 0; leaves = nodes = full = 0; bad = []
for name, F, _, badv in r:
    if not badv: continue
    q, cq = gen43.QD[name]
    for m in badv:
        tot += 1
        c = Ctx(q, [tuple(e) for e in cq], [tuple(e) for e in F], m)
        st = {'node': 0, 'leaf': 0, 'full': 0}
        try:
            tree(c, c.order(), [], st); ok += 1; leaves += st['leaf']; nodes += st['node']; full += st['full']
        except Exception as e:
            bad.append((name, F, m, str(e)[:80]))
print('vectors', tot, 'closed by mirror', ok, 'nodes', nodes, 'leaves', leaves, 'full', full)
print('not closed:', bad[:10])
