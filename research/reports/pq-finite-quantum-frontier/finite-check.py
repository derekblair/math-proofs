from fractions import Fraction as Q
from itertools import product
def calc(rows,F):
 return sum(__import__('math').prod(p for _,p in a)*max(__import__('math').prod(x for i,(x,_) in enumerate(a) if i not in S) for S in F) for a in product(*rows))
def erase(M,g):
 r=Q(1,M); q=(g-r)/(1-r)
 return [(r,1-q),(Q(1),q)]
rows=[[(Q(1,2),Q(1,3)),(Q(2,3),Q(2,3))],[(Q(1,2),Q(1,2)),(Q(3,4),Q(1,2))],[(Q(1,2),Q(3,4)),(Q(4,5),Q(1,4))]]
g=[sum(x*p for x,p in r) for r in rows]
all_sets=[frozenset(i for i in range(3) if m>>i&1) for m in range(8)]
for f in range(1,256):
 F=[S for j,S in enumerate(all_sets) if f>>j&1]
 assert calc(rows,F)<=calc([erase(2,h) for h in g],F)
q=Q(1,2)
rows=[erase(2,Q(3,4))]*3
def opts(A,B): return set(frozenset(set(i+j)) for i in [()]+[(x,) for x in A] for j in [()]+[(x,) for x in B])
for A,B,expected in [([0,1],[1,2],Q(15,16)),([0,1],[0,1],Q(3,4)),([0,1],[1],Q(3,4))]:
 assert calc(rows,opts(A,B))==expected
print('255 terminal families satisfy exact chord upper; epoch fixtures 15/16, 3/4, 3/4')
rows=[erase(2,Q(3,4))]*2
assert calc(rows,[{0},{1}])==Q(7,8)
assert calc(rows,[{0}])==Q(3,4)
print('strict staged/upfront gap 3/4 vs 7/8')
