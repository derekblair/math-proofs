"""Independent slope −2 proof: exact weighted supports and ternary compensation."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import lcm
from pathlib import Path
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
import json,sys
k=int(sys.argv[1])
data=json.loads(Path(sys.argv[2]).read_text())
rows=[[data["words"][j][0],list(map(int,data["words"][j][1])),links] for j,links in data["rows"]]
assert k==-2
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
def order(H,v):
    C={p:Fraction(c) for p,c in v}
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

def projected(n):
    out=set()
    def rec(e,j,w,used,c):
        z=len(w);s=1-2*(z%2)
        if z==n:
            if e==0 and abs(j)==1 and w[0]!=w[-1]:
                if not all(max(es)-min(es)<=9 for q in (0,1) if (es:=[e for s,e in used if s==q])):return
                d=pack(c)
                m=min(e for (e,_),a in d)
                out.add(tuple(((e-m,0),a if j>0 else -a) for (e,_),a in d))
            return
        for k0 in range(3):
            if w and w[-1]==k0:continue
            v=e+s*(0,1,-2)[k0]
            u=((z+1)%2,v)
            if z+1<n and u in used:continue
            if z+1==n and v:continue
            D=c.copy()
            if k0==2:D[max(e,v),0]+=s
            rec(v,j+s*(k0==2),w+(k0,),used|{u},D)
    rec(0,0,(),{(0,0)},Counter())
    return out
RET=projected(8)|projected(16)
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
    for p in (3,5,7):
        if len(pool)<p:continue
        boundary[p,'eligible']+=1
        for sel in combinations(pool,p):
            HA=hnf(base+tuple(sorted(set(aug(z) for _,z in sel))))
            if not HA:
                boundary[p,'residual']+=1
                continue
            S={e for row in HA for (e,_),_ in row}
            found=0
            for d in RET:
                for off in sorted(S):
                    v=tuple(((e+off,0),a) for (e,_),a in d)
                    if not all(e in S for (e,_),a in v):continue
                    m=order(HA,v)
                    if m and m&(m-1)==0:
                        found=m;break
                if found:break
            if found:
                boundary[p,'unit' if found==1 else '2-power']+=1
                continue
            def conv(q):
                C=Counter()
                for (e,j),c in q:C[e,0]+=c;C[e,1]+=j*c
                return pack(C)
            assert p==3
            U=tuple(conv(q) for q in H)
            L=hnf(U+tuple(tuple(((e,1),c) for (e,j),c in q if j==0) for q in U)+
                  tuple((((e,1),3),) for e in levels))
            B=[tuple((a,n if r==1 else -n) for a,n in conv(q)) for r,q in sel]
            if any(member(L,minus(x,y)) for x,y in combinations(B,2)):
                boundary[p,'duplicate']+=1
            else:
                boundary[p,'residual']+=1;residual.append((p,i,sel,sorted(e for e in S if (q:=order(HA,(((e,0),1),))) and q&(q-1)==0),H))
    for z,j in zip(eq,links):
        assert not member(H,z)
        new=hnf(H+tuple(tuple(((e,t+d),c) for (e,t),c in z) for d in range(-2,3)))
        verify(j,new)

verify(0,())
assert len(rows)==len(seen)
assert len(residual)==8 and {i for p,i,sel,allowed,H in residual}=={1,225}
for p,i,sel,allowed,H in residual:
    assert p==3 and {3,5,6}<=set(allowed)
    assert all(r==1 and all(e in (3,5,6) for (e,j),n in q) for r,q in sel)
W=('0201010210102101','0210101020102101','0201010212012101')
def good(f,u,w):
    e=1;b=0;S=[(0,e,b)]
    for j,c in enumerate(map(int,w)):
        s=1-2*(j%2)
        ee=e+s*(0,1,-2)[c]
        if c==2:
            q=max(e,ee)
            assert q in f
            b=(b+s*(f[q]+u))%3
        e=ee
        S.append(((j+1)%2,e,b))
    assert all(max(E)-min(E)<=9 for z in (0,1) if (E:=[e for s,e,b in S if s==z]))
    return S[0]==S[-1] and len(set(S[:-1]))==16
results=Counter()
for abc in product(range(3),repeat=3):
    f=dict(zip((3,5,6),abc))
    if not any(len({sum(n*f[e] for (e,j),n in q)%3 for r,q in sel})==3
               for p,i,sel,allowed,H in residual):continue
    options=[(u,w) for u in range(3) for w in W if good(f,u,w)]
    assert options
    results['ordinary' if options[0][0]==0 else 'compensated']+=1
assert results==Counter({'ordinary':8,'compensated':4})
for key in sorted(boundary): print(*key,boundary[key])
print("ternary branch repairs",sorted(results.items()),"at nodes",sorted({i for _,i,_,_,_ in residual}))
print("complete",len(seen),"span",bounds,"word counts",sorted(stats.items()))
