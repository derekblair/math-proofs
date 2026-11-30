from itertools import permutations, combinations
from audit import RELATIONS

P=list(permutations(range(5)))
E=list(combinations(range(5),2))

def representative(s):
    return min(tuple(sorted((p[i],p[j]) for i,j in side))
               for p in P for side in (s,tuple((j,i) for i,j in s)))

shapes=set()
for s in combinations(E,4):
    if all((i,l) in s for i,j in s for k,l in s if j==k):
        shapes.add(representative(s))
expected={representative(edges) for edges in RELATIONS.values()}
assert len(expected)==6 and expected==shapes
print('All six strict four-comparison anchor orders checked up to relabeling and duality.')
