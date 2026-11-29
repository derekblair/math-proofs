"""Independent edge-flow certificate verifier for the locally unwrapped coset case."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json
import sys

def fmt(S):return tuple(sorted((p,c) for p,c in S.items() if c))
def polygon(f,g):
    z=Counter(dict(f));z.subtract(dict(g))
    f0={k:c for k,c in z.items() if c}
    P={}
    for x in {p for p,q,e in f0 if e==0}:
        ys=[j for p,j,e in f0 if p==x and e==0]
        t=0
        for y in range(min(ys),max(ys)+1):
            t+=f0.get((x,y,0),0)
            if t:P[x,y]=t
        assert not t
    b=Counter()
    for (x,y),s in P.items():
        b[x,y,0]+=s;b[x+1,y,1]+=s;b[x,y+1,0]-=s;b[x,y,1]-=s
    assert {k:e for k,e in b.items() if e}==f0
    return fmt(P)

def calc(X):
    side=0;x=y=0;F=Counter()
    ret=[(0,0,0,())]
    for label in X:
        assert label in (0,1,2)
        sig=1-2*side
        if label:
            a=x+sig*(label==1);b=y+sig*(label==2)
            p,q=(x,y) if sig==1 else (a,b)
            F[p,q,label-1]+=sig
            x,y=a,b
        side=1-side
        ret.append((side,x,y,fmt(F)))
    return ret

@lru_cache(maxsize=4096)
def hnf(rows):
    cols=sorted({t for row in rows for t,c in row},reverse=True)
    if not cols:return ()
    H=hermite_normal_form(Matrix([[dict(row).get(t,0) for t in cols] for row in rows]).T)
    return tuple(tuple(sorted((cols[j],int(H[j,k])) for j in range(H.rows) if H[j,k])) for k in range(H.cols-1,-1,-1))
def residue(H,w):
    a=Counter(dict(w))
    for r in H:
        p,d=r[0]
        assert d>0
        q=a[p]//d
        if q:
            for s,c in r:a[s]-=q*c
    return fmt(a)
def verify(path):
    cert=json.loads(Path(path).read_text())
    seen={};span=0;depth=0;counts=Counter()
    def visit(i,H,k):
        nonlocal span,depth
        assert 0<=i<len(cert)
        if i in seen:
            assert seen[i]==H
            return
        seen[i]=H
        depth=max(depth,k)
        x,y,word,links=cert[i]
        assert x==y==0 and len(word) in (4,8,16,32) and all(a!=b for a,b in zip(word,word[1:]+word[:1]))
        counts[len(word)]+=1
        P=calc(word)
        assert P[0][:3]==P[-1][:3]
        assert residue(H,polygon(P[0][3],P[-1][3]))==()
        forms=set()
        for (u,r,s,f),(v,t,z,g) in combinations(P[:-1],2):
            if u!=v:continue
            d=abs(r-t)+abs(s-z)
            span=max(span,d)
            if d:continue
            a=polygon(f,g)
            assert a
            if a[0][1]<0:a=tuple((p,-e) for p,e in a)
            forms.add(a)
        assert len(forms)==len(links)
        for a,j in zip(sorted(forms),links):
            assert residue(H,a)
            K=hnf(H+(a,))
            assert K!=H
            visit(j,K,k+1)
    visit(0,(),0)
    assert set(seen)==set(range(len(cert)))
    print('local metabelian Schreier certificate',len(cert),'nodes; lengths',dict(sorted(counts.items())),'span',span,'max depth',depth)
verify(sys.argv[1] if len(sys.argv)>1 else 'local-schreier-cert.json')
