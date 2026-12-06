import json, collections, sys
sys.path.insert(0, '.')
from common import *
for E in range(0, 18):
    rs = [(r, len(resid(REPS[r], E)[0])) for r in range(11)]
    print(E, [(r, n) for r, n in rs if n])
V = json.load(open('/workspace/research/STRC6/k4d9/lean_probe/gen/vectors43.json'))
V += json.load(open('/workspace/research/STRC6/k4d9/lean_probe/gen/vectors43_k5.json'))
byQ = collections.defaultdict(set); Qinfo = {}
for v in V:
    byQ[(v['Q'], v['gi'])].add(tuple(v['m'])); Qinfo[v['Q']] = (v['q'], [tuple(x) for x in v['cq']], v['shape'])
print('Qs with vectors', len(Qinfo), collections.Counter(s for _, _, s in Qinfo.values()))
# check aut coverage for each (Q, F) with vectors
bad = 0
for (Q, gi), S in byQ.items():
    r = GI4.index(gi); F = REPS[r]; q, cq, sh = Qinfo[Q]; E = len(cq)
    R, _ = resid(F, E)
    for m in R:
        if not any(isAut(F, p) and tuple(permV(p, m)) in S for p in PERMS4): bad += 1
print('aut-uncovered', bad)
