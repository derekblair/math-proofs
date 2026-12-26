"""Literal conjugacy-orbit test for one binary irreducible W head and kernel."""
from itertools import product
from collections import Counter,deque

def times2(a):
    return (a<<1)^ (7 if a&2 else 0)

def census(f):
    F4=range(4)
    unclaimed=set(product(product(F4,repeat=f),F4))
    counts=Counter()
    while unclaimed:
        L,a=unclaimed.pop()
        q=deque([(L,a)])
        U={0}
        for c in L:
            U|={u^c for u in U}
        r=len(U).bit_length()-1
        counts[r,bool(a)]+=1
        while q:
            z,b=q.popleft()
            neighbors=[(tuple(map(times2,z)),times2(b))]
            for i in range(f):
                for j in range(f):
                    if i==j:continue
                    w=list(z);w[i]^=w[j];neighbors.append((tuple(w),b))
            for k in neighbors:
                if k in unclaimed:
                    unclaimed.remove(k)
                    q.append(k)
    return dict(sorted(counts.items()))

for f in range(1,6):
    out=census(f)
    expected={(0,False):1,(0,True):1,(1,False):1,(1,True):3}
    if f>=2:expected.update({(2,False):1,(2,True):1})
    assert out==expected
    print('C3-MOVING-JOINT-SCALAR-ORBITS',f,sorted(out.items()))
