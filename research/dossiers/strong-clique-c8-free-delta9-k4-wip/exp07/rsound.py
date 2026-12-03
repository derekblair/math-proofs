# exp07/rsound.py (native soundness self-test of the GATE0A rules): random (GU, m, D); satw (exp06) decides whether a C8-free
# witness of the relaxation exists. Every hypothesis the rules use holds in such a witness, so a rule firing on a satw-SAT
# instance would be a soundness bug. Also cross-checks rfind against rcheck on every firing instance.
import random, itertools, sys, json
sys.path.insert(0, '../exp06'); sys.path.insert(0, '.')
from satw import solve; from rfind import find; from rcheck import check
rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); st = {}; bad = 0
for t in range(n):
    D = rng.choice([6, 7, 8, 9])
    GU = [list(e) for e in itertools.combinations(range(7), 2) if rng.random() < rng.choice([0.2, 0.35, 0.5])]
    E = {frozenset(e) for e in GU}
    cap = [D - sum(1 for y in range(7) if y != x and frozenset((x, y)) in E) for x in range(7)]
    if min(cap) < 0: continue
    m = [rng.randint(0, cap[x]) if rng.random() < 0.8 else min(cap[x], 3) for x in range(7)]
    if sum(m) > 30: continue
    f = find(GU, m, D)
    if f is not None: assert check(GU, m, D, f) == 'OK', (GU, m, D, f)
    r = solve(GU, m, D, 20)["status"]
    k = (f['rule'] if f else 'none', r); st[k] = st.get(k, 0) + 1
    print(t, k, flush=True)
    if f and r == "SAT": bad += 1; print("BAD", GU, m, D, f, flush=True)
print('RSOUND', sorted(st.items()), 'bad', bad)
