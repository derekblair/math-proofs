from itertools import combinations, product
from random import Random

rng = Random(2872026)
checked = 0
for n in range(5, 20):
    arc = list(combinations(range(n), 2))
    for _ in range(200):
        good, ports = set(), {}
        for i in range(n-2):
            for s,j in enumerate(rng.sample(range(i+1,n),2), 1):
                good.add((i,j)); ports[(i,j)] = (s,0)
        deg = [sum(i in e for e in good) for i in range(n)]
        tiles = {i for i in range(n-2) if deg[i] <= 4}
        good = {e for e in good if e[0] in tiles}
        defect = set()
        for i,j in rng.sample(arc,len(arc)):
            e = (i,j)
            if e in good: continue
            if any(v in tiles and sum(v in b for b in good|defect) >= 4 for v in e):
                continue
            if any(sum(v in b for b in good|defect) < 4 for v in e):
                defect.add(e)
        Q = good|defect
        if any(sum(i in e for e in Q)<4 for i in range(n)): continue
        assert all(sum(i==a for a,b in good)<=2 for i in range(n))
        assert all(sum((a<i<=b) for a,b in Q)<=2*len(defect) for i in range(n+1))
        edges = set()
        for a,b in Q:
            s,t = ports[(a,b)] if (a,b) in good else (0,0)
            edges.add(((a,s),(b,t)))
        for v in tiles:
            edges.update(((v,a),(v,b)) for a,b in combinations(range(3),2))
        order = []
        for v in range(n):
            vs = [(v,s) for s in range(3 if v in tiles else 1)]
            order.extend(sorted(vs,key=lambda w: sum((z[0]>v)-(z[0]<v)
              for e in edges if w in e for z in e if z!=w)))
        pos = {v:i for i,v in enumerate(order)}
        assert all(sum((pos[a]<i)!=(pos[b]<i) for a,b in edges)<=2*len(defect)+2
            for i in range(len(order)+1))
        checked += 1

for k in range(3,13):
    for orientation in product((0,1),repeat=k):
        # Every cyclic good edge contributes a slot to its directed tail.
        active = sum(bool((orientation[(i-1)%k]==0)+(orientation[i]==1)) for i in range(k))
        assert (k+1)//2 <= active <= k
        assert k+active <= 2*k <= k+2*active
print(f'{checked} quotient/expansion controls; 8184 cycle orientations')
