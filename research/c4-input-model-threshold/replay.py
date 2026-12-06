from itertools import product
from collections import Counter

def normalize(x,p):
    q=next(v for v in x if v)
    return tuple(v*pow(q,-1,p)%p for v in x)

def check(p):
    F=sorted({normalize(x,p) for x in product(range(p),repeat=3) if any(x)})
    E={(u,v) for u,x in enumerate(F) for v,y in enumerate(F)
       if not sum(a*b for a,b in zip(x,y))%p}
    n=len(F);D=p+1
    A=[{v for x,v in E if x==u} for u in range(n)]
    assert len(E)==n*D and all(len(a)==D for a in A)
    assert all(len(A[u]&A[v])==1 for u in range(n) for v in range(u))
    hit=Counter()
    for u,j in sorted(E):
        k=0
        for v,l in sorted(E):
            if v==u or l==j or (u,l) in E or (v,j) in E:continue
            k+=1;hit[u,j]+=1;hit[v,l]+=1
            assert sum(1 for x in range(n) if x not in (u,v) and l in A[x]
                       and A[x]&(A[u]-{j}))>=p-1
        assert k==p**3
    assert set(hit.values())=={2*p**3}
    print('p',p,'vertices',2*n,'edges',len(E),'ordered switches',len(E)*p**3)

for p in (2,3,5,7):check(p)
print('PASS exact C4-free incidence, regular switch counts and witness survival')
