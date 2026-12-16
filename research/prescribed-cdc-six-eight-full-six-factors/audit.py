#!/usr/bin/env python3
from itertools import combinations, permutations

def profile(t):
    if isinstance(t,int): return {(0,1<<t)}
    a,b=map(profile,t)
    x={(v^z,p^q^z) for p,v in a for q,z in b}
    return x|{(p,p^v) for p,v in x}
T=((0,1),(2,(3,(4,5))))
assert len({v for p,v in profile(T)})==11
print("literal six-support minimum: 11 low words",T)

MASK=(0,1,2)
def append(rec,kind):
    return ((rec[1],rec[0],rec[2]) if kind==0 else (rec[2],rec[0],rec[1]))
for pat in range(128):
    W={(P,0,0) for P in permutations(MASK)}
    for i in range(8):
        if i and pat>>(i-1)&1:
            W={(append(P,k),a,b) for P,a,b in W for k in (0,1)}
        V=set()
        for P,a,b in W:
            for k in (0,1):
                choice=P[2 if k==0 else 1]
                if choice!=2:V.add((append(P,k),a+(choice==0),b+(choice==1)))
        W=V
    assert any(a==5 and b==3 and P[0]!=0 for P,a,b in W)
print("independent palette recoding 128/128 supports target counts 5,3 and seed axis not majority")

q3_edges=[(i,i^k) for i in range(8) for k in (1,2,4) if i<i^k]
for m in range(1,255):
    cut=sum((m>>p^m>>q)&1 for p,q in q3_edges)
    assert cut>=3 and (cut!=3 or m.bit_count() in (1,7))
print("all 254 partial Q3 subsets obey sharp edge boundary law")

D={0,1,2,4,5,6,8,9,10,15,16}
X={16^a for a in D-{16}}
def span(a):
    r={0}
    for x in a:r|={s^x for s in r}
    return r
assert 0 in D and len(span(D))==len(span(X))==32
assert {len({d^w for d in D for w in (0,x,y,x^y)}) for x,y in combinations(X,2)}=={28}
print("seven-factor 5+2 marginal-only obstruction: 45 independent high pairs all cover 28/32")
