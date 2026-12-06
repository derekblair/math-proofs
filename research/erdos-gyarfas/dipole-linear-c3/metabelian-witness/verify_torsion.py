from itertools import combinations
from functools import lru_cache
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import sys

D=0;CENTER=21
Z=()
def add(a,b,m=1):return tuple(x+m*y for x,y in zip(a,b))
@lru_cache(maxsize=2048)
def lattice(rows):
    active=[j for j in range(D-1,-1,-1) if any(r[j] for r in rows)]
    if not active:return ()
    H=hermite_normal_form(Matrix([[r[j] for j in active] for r in rows]).T)
    place={j:i for i,j in enumerate(active)}
    return tuple(tuple(int(H[place[i],j]) if i in place else 0 for i in range(D))
                 for j in range(H.cols-1,-1,-1))
def normal(H,v):
    for r in H:
        j=next(j for j,n in enumerate(r) if n)
        assert r[j]>0
        q=v[j]//r[j]
        if q:v=add(v,r,-q)
    return v

def verify(filename):
    global D,Z
    nodes={}; root=None
    for line in Path(filename).read_text().splitlines():
        typ,*a=line.split()
        a=list(map(int,a))
        if typ=='root':
            assert root is None
            torsion,slope,root=a
        elif typ=='parallel':
            j,u,v=a;assert j not in nodes and 0<=v<u<3
            nodes[j]=((),(u,v))
        else:
            assert typ=='node'
            i,m,*a=a
            assert i not in nodes and m in (5,9,17,33) and (len(a)-m)%3==0
            trips=list(zip(*[iter(a[m:])]*3));links={(u,v):w for u,v,w in trips}
            assert len(trips)==len(links)
            nodes[i]=(a[:m],links)
    assert root is not None and (torsion,slope) in ((2,0),(3,0),(4,0),(2,-1))
    D=(2*CENTER+1)*torsion;Z=(0,)*D
    seen={}
    span=0
    def visit(i,H):
        nonlocal span
        if i in seen:
            assert seen[i]==H
            return
        seen[i]=H
        w,links=nodes[i]
        def step(s,t):
            u,e,b,v=s;assert 0<=t<3
            m=1-2*u;j=e+(0,1,slope)[t]*m
            n=(b+m*(t==2))%torsion
            if t==2:
                l=(e if m==1 else j)+CENTER
                p=b if m==1 else n
                assert 0<=l<=2*CENTER
                vv=list(v);vv[torsion*l+p]+=m
                v=normal(H,tuple(vv))
            return 1-u,j,n,v
        x=(0,0,0,Z)
        if not w:
            a,b=links
            assert step(x,a)==step(x,b)
            return
        assert w[0]==0
        states=[x]
        for a in w[1:]:states.append(step(states[-1],a))
        assert states[0]==states[-1]
        actual={}
        for j,i0 in combinations(range(len(states)-1),2):
            u,e,b,f=states[i0];v,d,c,g=states[j]
            if u!=v:continue
            span=max(span,abs(e-d))
            if (e,b)!=(d,c):continue
            h=add(f,g,-1)
            support=[k//torsion for k,x in enumerate(h) if x]
            assert support
            New=H
            for t in range(max(-5,-min(support)),min(5,2*CENTER-max(support))+1):
                for r in range(torsion):
                    hh=[0]*D
                    for i1 in range(min(support),max(support)+1):
                        for j1 in range(torsion):
                            hh[torsion*(i1+t)+(j1+r)%torsion]=h[torsion*i1+j1]
                    New=lattice(New+(tuple(hh),))
            assert New!=H and (i0,j) in links
            actual[i0,j]=New
        assert actual.keys()==links.keys()
        for pair,R in actual.items():visit(links[pair],R)
    visit(root,())
    assert set(seen)==set(nodes)
    print(torsion,slope,'checked lattices',len(seen),'max same-side exponent difference',span)
for name in sys.argv[1:] or ('torsion-2-0.cert','torsion-3-0.cert','torsion-4-0.cert','torsion-2-neg.cert'): verify(name)
