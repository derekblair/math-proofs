from itertools import permutations, combinations
from audit import RELATIONS

P=list(permutations(range(5)))
E=list(combinations(range(5),2))

def representative(s):
    return min(tuple(sorted((p[i],p[j]) for i,j in side))
               for p in P for side in (s,tuple((j,i) for i,j in s)))

bySize = {}
for nEdges in range(11):
    visited=set()
    for s in combinations(E,nEdges):
        if all((i,l) in s for i,j in s for k,l in s if j==k):
            visited.add(representative(s))
    bySize[nEdges]=visited
assert [len(bySize[i]) for i in range(11)]==[1,1,2,4,6,6,7,5,4,2,1]
assert sum(map(len,bySize.values()))==39
expected={representative(edges) for edges in RELATIONS.values()}
assert len(expected)==12 and expected==set().union(*(bySize[i] for i in range(7,11)))
print('All twelve strict 7–10 comparison anchor orders checked; all sizes give 39 representatives up to relabeling and duality.')
