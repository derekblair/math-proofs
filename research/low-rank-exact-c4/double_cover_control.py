"""Independent original-cycle enumeration over literal small simple graphs."""
from collections import Counter
from itertools import combinations, permutations
from rank import finite_count

def check(n,es,p):
    edge=set(es)
    L=[{v for v in range(n) if (min(u,v),max(u,v)) in edge}
       for u in range(n)]
    def is_cycle(us):
        return all((min(x,y),max(x,y)) in edge
                   for x,y in zip(us,us[1:]+us[:1]))
    total=0
    for a,b,c,d in combinations(range(n),4):
        total+=sum(is_cycle((a,)+xs) for xs in permutations((b,c,d)))//2
    count,d=finite_count(L,n,p,Counter())
    assert count==2*total,(n,es,p,count,total)

for p,k in ((2,5),(3,4),(5,3)):
    total=0
    for n in range(1,k+1):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            check(n,[e for i,e in enumerate(edges) if mask>>i&1],p)
            total+=1
    print(f"PASS field {p}, {total} undirected double-cover counts",flush=True)
