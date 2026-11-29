"""Independent literal cycle oracles on all 3-by-4 bipartite graphs."""
from itertools import combinations
from pathlib import Path
code = Path(__file__).with_name("replay.py").read_text()
functions = code.split("S=Counter();rng=",1)[0]
ns = {}
exec(compile(functions, 'replay.py', 'exec'), ns)
rows, cols = range(3), range(4)
rects = [(a,b,c,d) for a,b in combinations(rows,2)
         for c,d in combinations(cols,2)]
hits = 0
for mask in range(4096):
    L = {i:{j for j in cols if mask >> (4*i+j) & 1} for i in rows}
    expected = sum(c in L[a] and d in L[a] and c in L[b] and d in L[b]
                   for a,b,c,d in rects)
    for r in range(5):
        result, _ = ns['count'](L,r)
        assert result == expected, (mask,r)
    if expected:
        points = ns['witness'](L,2,cols)
        a,b = sorted(x for s,x in points if s == 0)
        c,d = sorted(x for s,x in points if s == 1)
        assert (a,b,c,d) in rects and all(j in L[i] for i in (a,b) for j in (c,d))
        hits += 1
print(f"PASS 4096 graphs, 20480 exact counts, {hits} literal witnesses")
