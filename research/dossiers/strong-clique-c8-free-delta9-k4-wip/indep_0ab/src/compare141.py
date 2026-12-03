# INDEP0AB compare141.py: compare my independently derived open (F,m,g) orbits (a70 'O' lines) with exp05 json,
# up to simultaneous relabelling of U (canonical form over all 5040 permutations).
import json, sys, itertools
EI = {}; k = 0
for i in range(7):
    for j in range(i + 1, 7): EI[(i, j)] = k; k += 1
PERMS = list(itertools.permutations(range(7)))
def canon(edges, m):
    best = None
    for p in PERMS:
        e2 = sorted(tuple(sorted((p[a], p[b]))) for a, b in edges)
        m2 = [0] * 7
        for i in range(7): m2[p[i]] = m[i]
        key = (tuple(e2), tuple(m2))
        if best is None or key < best: best = key
    return best
def mask_edges(mask):
    return [pr for pr, e in EI.items() if mask >> e & 1]
mine = {}; mine_raw = {}
for line in open(sys.argv[1]):
    if not line.startswith('O '): continue
    t = line.split(); mask = int(t[2]); g = int(t[3]); m = list(map(int, t[5:12])); rb = int(t[12])
    key = (g, canon(mask_edges(mask), m))
    mine.setdefault(key, []).append(rb); mine_raw[g] = mine_raw.get(g, 0) + 1
theirs = {}
for o in json.load(open(sys.argv[2])):
    key = (o['g'], canon([tuple(e) for e in o['GU_edges']], o['m']))
    theirs[key] = theirs.get(key, 0) + 1
print('my raw open by g:', mine_raw)
print('my orbits:', len(mine), 'by g', {g: sum(1 for k in mine if k[0] == g) for g in range(25) if any(k[0] == g for k in mine)})
print('their entries:', sum(theirs.values()), 'distinct orbits', len(theirs))
print('mine - theirs:', len(set(mine) - set(theirs)), ' theirs - mine:', len(set(theirs) - set(mine)))
dup = [k for k, v in theirs.items() if v > 1]; print('their duplicates:', len(dup))
Fcls = {g: len({k[1][0] for k in mine if k[0] == g}) for g in range(3)}; print('F-classes by g:', Fcls)
unc = [k for k, v in mine.items() if all(r == 0 for r in v)]
print('orbits with NO rule firing (my C rules):', len(unc))
from collections import Counter
print('rule bit frequency over my orbits (any firing):', Counter(b for k, v in mine.items() for b in range(5) if v[0] >> b & 1))
for k in sorted(set(mine) ^ set(theirs))[:10]: print('DIFF', k)
