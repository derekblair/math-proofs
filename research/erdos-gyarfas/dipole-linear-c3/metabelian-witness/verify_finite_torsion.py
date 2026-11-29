from itertools import combinations
from functools import lru_cache
from pathlib import Path
from math import gcd
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import sys

D=56
Z=(0,)*D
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

def verify(filename,d,k,n,c):
    def norm(x,y):
        a,b=divmod(x,n)
        return d*b+(y-a*c)%d
    if any(abs(a)+abs(b)<=4 and gcd(a,b)==1 and norm(a+k*b,b)==0
           for a in range(-4,5) for b in range(-4,5)):
        assert not Path(filename).read_text().strip()
        return None
    size=d*n
    assert size<=28
    nodes={}; root=None
    def sum_g(i,j):
        x,t=divmod(i,d);y,u=divmod(j,d)
        return norm(x+y,t+u)
    def minus_g(i):
        p,q=divmod(i,d);return norm(-p,-q)
    labels=(0,norm(1,0),norm(k,1))
    for line in Path(filename).read_text().splitlines():
        typ,*a=line.split()
        a=list(map(int,a))
        if typ=='root':
            assert root is None
            dd,kk,nn,cc,root=a
            assert (dd,kk,nn,cc)==(d,k,n,c)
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
    assert root is not None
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
            u,e,v=s;assert 0<=t<3
            if not t:return (1-u,e,v)
            x=labels[t]
            if u: x=minus_g(x)
            j=sum_g(e,x)
            pos=(t-1)*size+(e if not u else j)
            vv=list(v);vv[pos]+=1-2*u
            return 1-u,j,normal(H,tuple(vv))
        x=(0,0,Z)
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
            u,e,f=states[i0];v,d,g=states[j]
            if u!=v:continue
            span=max(span,abs(e-d))
            if e!=d:continue
            h=add(f,g,-1)
            assert any(h)
            New=H
            for t in range(size):
                h2=[0]*D
                for i1 in range(2):
                    for j1 in range(size):
                        h2[i1*size+sum_g(j1,t)]=h[i1*size+j1]
                New=lattice(New+(tuple(h2),))
            assert New!=H and (i0,j) in links
            actual[i0,j]=New
        assert actual.keys()==links.keys()
        for pair,R in actual.items():visit(links[pair],R)
    visit(root,())
    assert set(seen)==set(nodes)
    return len(seen)
if __name__=='__main__':
    root=Path(sys.argv[1] if len(sys.argv)>1 else "finite-torsion")
    reported=set()
    for d,k,span in ((2,0,3),(3,0,5),(4,0,7),(2,-1,8)):
        skip=proof=checked=0
        for n in range(1,span+1):
            for c in range(d):
                stem=f"{d}.{k}.{n}.{c}.cert"
                reported.add(stem)
                answer=verify(root/stem,d,k,n,c)
                if answer is None:skip+=1
                else:proof+=1;checked+=answer
        print((d,k),'cases',proof,'primitive exclusions',skip,'proof nodes',checked,flush=True)
    assert {p.name for p in root.glob("*.cert")}==reported
