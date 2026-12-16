"""Independent exact Laurent collision replay with a union-bound profile."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from math import lcm
from pathlib import Path
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
import json,sys
k=int(sys.argv[1])
rows=json.loads(Path(sys.argv[2]).read_text())
assert k==2
def pack(c):
    return tuple(sorted((p,v) for p,v in c.items() if v))
def minus(a,b):
    c=Counter(dict(a));c.subtract(dict(b));return pack(c)
@lru_cache(maxsize=4096)
def profile(origin,w):
    e,r=origin
    P=[(0,e,r,0,())]; marks=[]
    assert r in (0,1)
    for i,l in enumerate(w):
        d=1-2*(i%2)
        assert l in (0,1,2)
        if l==1:e+=d
        if l==2:
            left=r if d>0 else 1-r
            marks.append(((e,left),d,left*d))
            r=1-r
        C=Counter();j=0
        for er,q,u in reversed(marks):
            C[er,j+(u if q<0 else 0)]+=q
            j+=u
        P.append((1-i%2,e,r,j,pack(C)))
    assert P[-1][:4]==P[0][:4]
    eq=set();mix=set();span=0
    for a,b in combinations(P[:-1],2):
        if a[0]!=b[0]:continue
        span=max(span,abs(a[1]-b[1]))
        if a[:3]!=b[:3]:continue
        if a[3]==b[3]:
            v=minus(a[4],b[4]);assert v
            if v[0][1]<0:v=tuple((z,-n) for z,n in v)
            eq.add(v)
        else:
            lo,hi=sorted((a,b),key=lambda s:s[3]);assert hi[3]-lo[3]==1
            mix.add(tuple(((er,j-lo[3]),n) for (er,j),n in minus(lo[4],hi[4])))
    return P[-1][4],tuple(sorted(eq)),tuple(sorted(mix)),span
@lru_cache(maxsize=30000)
def hnf(rows):
    K=sorted({z for q in rows for z,c in q})
    if not K:return ()
    idx={e:i for i,e in enumerate(K)}
    M=[]
    for q in rows:
        a=[0]*len(K)
        for e,c in q:a[idx[e]]=c
        M.append(a)
    H=hermite_normal_form(DomainMatrix(M,(len(M),len(K)),ZZ).transpose())
    return tuple(tuple((e,c) for e,c in zip(K,row) if c) for row in H.transpose().to_list())
def member(H,v):
    return not v or hnf(H+(v,))==H
def order(H,e):
    C={((e,0),0):Fraction(1),((e,1),0):Fraction(1)}
    m=1
    for row in reversed(H):
        p,c=row[-1]
        q=C.get(p,Fraction(0))/c
        if q:
            m=lcm(m,q.denominator)
            for x,v in row:
                n=C.get(x,0)-q*v
                if n:C[x]=n
                else:C.pop(x,None)
    return m if not C else 0

seen={};stats=Counter();bounds=0; boundary=Counter(); res=[]
def aug(z):
    C=Counter()
    for (er,j),n in z:C[er,0]+=n
    return pack(C)
def verify(i,H):
    global bounds
    assert 0<=i<len(rows)
    if i in seen:
        assert seen[i]==H
        return
    seen[i]=H
    row=rows[i]
    U=hnf(tuple(aug(z) for z in H))
    if row[0]=='base':
        _,e=row
        assert order(U,e)==1
        stats['base']+=1
        return
    o,w,links=row
    assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,eq,mix,span=profile(tuple(o),tuple(w))
    assert member(H,f) and len(eq)==len(links) and len(mix) in (0,1,2,3,8)
    bounds=max(bounds,span)
    stats['C'+str(len(w))]+=1
    stats['mix'+str(len(mix))]+=1
    for p in (3,5,7):
        if len(mix)<p:continue
        boundary[p,'eligible']+=1
        for W in combinations(mix,p):
            HA=hnf(U+tuple(aug(z) for z in W))
            E={e for row in HA for ((e,r),j),c in row}
            orders={order(HA,e) for e in E}
            if 1 in orders:boundary[p,'unit']+=1
            elif any(n and n&(n-1)==0 for n in orders):
                boundary[p,'2-power']+=1
            else:
                boundary[p,'residual']+=1
                res.append((p,i,H,W))
    for z,j in zip(eq,links):
        assert not member(H,z)
        new=hnf(H+tuple(tuple(((er,t+d),c) for (er,t),c in z) for d in range(-2,3)))
        assert new!=H
        verify(j,new)
verify(0,())
assert len(rows)==len(seen)==2148
print('atlas',len(rows),bounds,dict(sorted(stats.items())))
for k in sorted(boundary):print(*k,boundary[k])
Path('RES.json').write_text(json.dumps(res,separators=(',',':'))+"\n")
print('residual nodes',{p:sorted({i for q,i,_,_ in res if p==q}) for p in (3,5,7)})
