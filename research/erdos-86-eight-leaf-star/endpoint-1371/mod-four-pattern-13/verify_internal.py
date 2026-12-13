"""Small independent checks for the modular identity and pattern-13 high branches."""
from collections import Counter
from itertools import combinations
def nbs(x):
    return {x^(1<<i) for i in range(8)}
for q in range(9):
    for n in range(9-q):
        au=8-q-2*n
        for t in range(9):
            if (t-q)%2==0:
                assert (((au-t)//2)&1)==(q&1)^((q>>1)&1)^(n&1)^((t>>1)&1)
for m,pressure in ((3,12),(4,16)):
    W={1,2,4,8,*[7,11,13,14][:m]}
    Q=Counter(y for x in W for y in nbs(x))
    assert sum(q//2 for q in Q.values())==pressure
    if m==3:
        V={x for x,q in Q.items() if q==4}-{0}
        assert V=={3,5,9}
        assert all((nbs(a)&nbs(b))-W==set() for a,b in combinations(V,2))
        assert all(any(Q[y]%2 for y in nbs(z))
                   for x in V for z in nbs(x)-W)
        assert min(abs(3*2-8+c)+abs(8-2*2-2*c)+abs(c)
                   for c in range(-2,1))>4
print("mod-four identity checked; pattern 13 with three or four interior triples impossible")
