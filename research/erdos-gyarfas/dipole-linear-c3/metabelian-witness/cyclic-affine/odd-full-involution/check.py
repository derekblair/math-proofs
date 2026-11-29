"""Independent modulo-period suffix verifier over odd fibers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy.polys.domains import ZZ, GF
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
import sys,json
D,k=map(int,sys.argv[1:3])
C=json.loads(Path(sys.argv[3]).read_text())
def pack(d):return tuple(sorted((k,v) for k,v in d.items() if v))
def dif(a,b):
    z=Counter(dict(a));z.subtract(dict(b));return pack(z)
@lru_cache(maxsize=2000)
def profile(e,word):
    states=[(0,e,())];Y=[]
    for i,j in enumerate(word):
        old=e;d=(-1)**i;e+=d*(0,1,k)[j]
        if j==2:Y.append((min(old,e) if k>0 else max(old,e),d))
        suffix=0;v=Counter()
        for s,di in reversed(Y):
            v[s,(suffix-(di<0))%D]+=di;suffix+=di
        states.append((1-i%2,e,pack(v)))
    assert states[-1][:2]==states[0][:2]
    maxspan=0;R=set()
    for s,t in combinations(states[:-1],2):
        if s[0]!=t[0]:continue
        maxspan=max(maxspan,abs(t[1]-s[1]))
        if s[1]==t[1]:
            r=dif(s[2],t[2]);assert r
            if r[0][1]<0:r=tuple((x,-a) for x,a in r)
            R.add(r)
    return states[-1][-1],tuple(sorted(R)),maxspan
@lru_cache(maxsize=25000)
def normal(rows):
    v=sorted({x for r in rows for x,c in r})
    if not v:return ()
    L=DomainMatrix([[dict(r).get(x,0) for r in rows] for x in v],(len(v),len(rows)),ZZ)
    H=hermite_normal_form(L)
    while H.shape[1]:
        Q=H.convert_to(GF(2)).nullspace().to_list()
        if not Q:break
        col=[]
        X=H.to_list()
        for i in range(len(v)):
            A=[]
            for d in Q:
                t=sum(int(c)*z for c,z in zip(d,X[i],strict=True))
                assert t%2==0
                A.append(t//2)
            col.append(A)
        H2=hermite_normal_form(H.hstack(DomainMatrix(col,(len(v),len(Q)),ZZ)))
        assert H2.to_list()!=X
        H=H2
    return tuple(tuple((i,int(a)) for i,a in zip(v,col) if a) for col in H.transpose().to_list())
def rem(H,r):
    V=Counter(dict(r))
    for line in reversed(H):
        i,c=line[-1]
        q=V[i]//c
        if q:
            for j,d in line:V[j]-=q*d
    return pack(V)
seen={};cases=Counter();bound=0;depth=0
def visit(i,H,level=1):
    global bound,depth
    if i in seen:
        assert H==seen[i]
        return
    assert 0<=i<len(C)
    seen[i]=H
    if len(seen)%1000==0:print('checked',len(seen),flush=True)
    o,w,links=C[i]
    assert all(t in (0,1,2) for t in w)
    assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,eq,span=profile(o,tuple(w))
    assert not rem(H,f) and len(links)==len(eq)
    cases[len(w)]+=1;bound=max(bound,span);depth=max(depth,level)
    for d,j in zip(eq,links):
        z=rem(H,d);assert z
        new=normal(H+tuple(tuple(((e,(v+r)%D),a) for (e,v),a in z) for r in range(D)))
        assert new!=H
        visit(j,new,level+1)
visit(0,())
assert len(seen)==len(C)
print('PASS',D,k,len(C),dict(sorted(cases.items())),bound,depth)
