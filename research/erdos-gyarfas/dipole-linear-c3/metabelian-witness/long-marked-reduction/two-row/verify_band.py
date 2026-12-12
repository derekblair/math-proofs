"""Independent suffix-power and exact integer-HNF checker for two-row bands."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy import Matrix
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import hermite_normal_form
import json,sys
mode=int(sys.argv[1])
assert mode in (0,1)
R=json.loads(Path(sys.argv[2]).read_text())
def norm(z):return tuple(sorted((k,v) for k,v in z.items() if v))
def diff(a,b):
    z=Counter(dict(a));z.subtract(dict(b));return norm(z)
def rel(x):return tuple((((x,y),0),1) for y in range(2))
def aug(H):
    for a in H:
        t=Counter()
        for (er,j),v in a:t[er,0]+=v
        yield norm(t)
def sat(H):
    while H.cols:
        N=DomainMatrix.from_Matrix(H).convert_to(GF(2)).nullspace().to_list()
        if not N:break
        U=[]
        for v in N:
            W=H*Matrix([int(x) for x in v])
            assert all(t%2==0 for t in W)
            U.append(Matrix([int(t)//2 for t in W]))
        J=hermite_normal_form(Matrix.hstack(H,*U));assert J!=H;H=J
    return H
@lru_cache(maxsize=30000)
def hnf(H,saturate=False):
    K=sorted({p for a in H for p,v in a})
    if not K:return ()
    B=hermite_normal_form(Matrix([[dict(a).get(p,0) for a in H] for p in K]))
    if saturate:B=sat(B)
    return tuple(tuple((p,int(B[j,i])) for j,p in enumerate(K) if B[j,i]) for i in range(B.cols))
def member(H,z,s=False):return not z or hnf(H+(z,),s)==H
@lru_cache(maxsize=3072)
def profile(origin,w):
    e,r=origin
    states=[(0,e,r,0,())]
    tape=[]
    for i,t in enumerate(w):
        d=1-2*(i%2)
        if t==1:e+=d
        if t==2:
            u=(r+d)%2
            a=r if d==1 else u
            delta=d if a==1 else 0
            tape.append(((e,a),d,delta))
            r=u
        v=Counter();z=0
        for at,sgn,winding in reversed(tape):
            p=z+min(winding,0)
            v[at,(p if mode==0 else 0)]+=sgn
            z+=winding
        states.append(((i+1)%2,e,r,(z if mode==0 else 0),norm(v)))
    assert states[0][:4]==states[-1][:4]
    P=set();M={};span=0
    for a,b in combinations(states[:-1],2):
        if a[0]!=b[0]:continue
        span=max(span,abs(a[1]-b[1]))
        if a[:3]!=b[:3]:continue
        if a[3]==b[3]:
            q=diff(a[4],b[4])
            assert q
            if q[0][1]<0:q=tuple((k,-c) for k,c in q)
            P.add(q)
        else:
            a,b=sorted((a,b),key=lambda t:t[3]);n=b[3]-a[3]
            M.setdefault(n,set()).add(tuple(((er,j-a[3]),c) for (er,j),c in diff(a[4],b[4])))
    return states[-1][-1],tuple(sorted(P)),{i:len(v) for i,v in M.items()},span
seen={};stats=Counter();profiles=Counter();span=0;depth=0
odd=mode==1
def go(i,H,d=0):
    global span,depth
    if i in seen:
        assert seen[i]==H
        return
    assert 0<=i<len(R)
    seen[i]=H
    depth=max(depth,d)
    z=R[i]
    if len(z)==2:
        tag,e=z
        assert tag in ("base","augmentation-color-cycle")
        A=hnf(tuple(aug(H)),odd)
        assert member(A,rel(e),odd)
        stats["base"]+=1
        return
    O,w,links=z
    assert O[1] in (0,1) and len(w) in (4,8,16,32)
    assert all(a in (0,1,2) and a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,p,m,s=profile(tuple(O),tuple(w))
    assert member(H,f,odd) and len(p)==len(links)
    stats[len(w)]+=1
    profiles[tuple(sorted(m.items()))]+=1
    span=max(span,s)
    for n,j in zip(p,links):
        assert not member(H,n,odd)
        K=hnf(H+tuple(tuple(((er,(p+a if mode==0 else 0)),c) for (er,p),c in n)
                      for a in (range(-2,3) if mode==0 else (0,))),odd)
        assert K!=H
        go(j,K,d+1)
go(0,())
assert len(seen)==len(R)
if mode==0:
    assert len(seen)==2148 and all(not p or (len(p)==1 and p[0][0]==1 and p[0][1]<=8) for p in profiles)
print("PASS",mode,len(R),stats,"span",span,"depth",depth)
print("profiles",profiles)
