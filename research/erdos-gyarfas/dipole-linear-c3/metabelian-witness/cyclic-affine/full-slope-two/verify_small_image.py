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
def profile(e,w):
    hs=[(0,e,0,())]; A=[]
    for i,t in enumerate(w):
        s=(-1)**i;old=e
        e+=s*(0,1,k)[t]
        if t==2:A.append((min(old,e) if k>0 else max(old,e),s))
        z=0;c=Counter()
        for lev,d in reversed(A):
            c[lev,z-(d<0)]+=d;z+=d
        hs.append((1-i%2,e,z,pack(c)))
    assert hs[0][:3]==hs[-1][:3]
    eq=set();mixed={};span=0
    for u,v in combinations(hs[:-1],2):
        if u[0]!=v[0]:continue
        span=max(span,abs(u[1]-v[1]))
        if u[1]!=v[1]:continue
        if u[2]==v[2]:
            z=minus(u[3],v[3]);assert z
            if z[0][1]<0:z=tuple((a,-c) for a,c in z)
            eq.add(z)
        else:
            a,b=sorted((u,v),key=lambda f:f[2])
            n=b[2]-a[2];assert n>0
            mixed.setdefault(n,set()).add(tuple(((e,j-a[2]),c) for (e,j),c in minus(a[3],b[3])))
    return hs[-1][3],tuple(sorted(eq)),tuple((r,len(mixed[r])) for r in sorted(mixed)),span,mixed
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
    C={(e,0):Fraction(1)}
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

seen={};prof=set();stats=Counter();bounds=0; boundary=Counter(); residual=[]
def verify(i,H):
    global bounds
    assert 0<=i<len(rows)
    if i in seen:
        assert seen[i]==H
        return
    seen[i]=H
    o,w,links=rows[i]
    assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,eq,mixed,span,forms=profile(o,tuple(w))
    assert member(H,f) and len(eq)==len(links)
    prof.add(mixed)
    stats[len(w)]+=1
    bounds=max(bounds,span)
    def aug(z):
        c=Counter()
        for (e,j),a in z:c[e,0]+=a
        return pack(c)
    pool=tuple(sorted({(r,z) for r,F in forms.items() for z in F}))
    levels=sorted({e for _,z in pool for (e,_),_ in z}|{e for z in H for (e,_),_ in z})
    base=hnf(tuple(aug(z) for z in H))
    for a1,a2 in ((3,3),(5,5),(7,7),(9,3),(9,9)):
        # The exact coverage threshold, after passing to (T-I)b in D.
        # Each gap-1 event accounts for one, each gap-2 for a1/a2.
        sub=[seq for n in range(1,len(pool)+1)
             for seq in combinations(pool,n)
             if sum(1 if r==1 else a1//a2 for r,z in seq)>=a1
             and sum(1 if r==1 else a1//a2 for r,z in seq)-min(1 if r==1 else a1//a2 for r,z in seq)<a1]
        if not sub:continue
        # Minimal weighted covering subsets suffice. At least one must
        # consist of nonempty events in any cover.
        boundary[a1,a2,'eligible']+=1
        for seq in sub:
            HA=hnf(base+tuple(sorted(set(aug(z) for _,z in seq))))
            orders=[order(HA,e) for e in levels]
            if 1 in orders:
                boundary[a1,a2,'unit']+=1
            elif any(m and m&(m-1)==0 for m in orders):
                boundary[a1,a2,'2-power']+=1
            else:
                assert (a1,a2)==(3,3) and len(seq)==3
                # T acts identically on D=C3 because T+I is invertible there.
                def conv(q):
                    out=Counter()
                    for (e,j),n in q:
                        out[e,0]+=n;out[e,1]+=n*j
                    return pack(out)
                def N(q):
                    return tuple(((e,1),n) for (e,j),n in q if j==0)
                U=tuple(conv(q) for q in H)
                L=hnf(U+tuple(N(q) for q in U)+tuple((((e,1),3),) for e in levels))
                B=[tuple((a,n if r==1 else -n) for a,n in conv(q)) for r,q in seq]
                assert any(member(L,minus(x,y)) for x,y in combinations(B,2))
                residual.append(i)
                boundary[a1,a2,'duplicate']+=1
    for z,j in zip(eq,links):
        assert not member(H,z)
        new=hnf(H+tuple(tuple(((e,t+d),c) for (e,t),c in z) for d in range(-2,3)))
        verify(j,new)

verify(0,())
assert len(rows)==len(seen)
assert sorted(residual)==[133,159,189,206,256,282,328,354]
for kk in sorted(boundary): print(*kk,boundary[kk])
print("duplicate repairs", sorted(residual))
print(k,len(rows),stats,"span",bounds)
print("componentwise maximal dedup profiles", [p for p in sorted(prof) if not any(p!=q and all(v<=dict(q).get(j,0) for j,v in p) for q in prof)])

if k == 2:
    assert len(rows) == 1324 and dict(stats) == {16:1062, 32:262} and bounds == 7
    assert all(dict(p).get(1, 0) <= 9 and dict(p).get(2, 0) <= 1
               and (2 not in dict(p) or dict(p).get(1, 0) <= 6)
               and all(r in (1,2) for r,_ in p) for p in prof)
