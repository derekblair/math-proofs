from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from random import Random

def pattern(r):
    E=[]
    p=[u>=r//2 for u in range(r)]
    for u,v in combinations(range(r),2):
        if p[u]!=p[v]:E.append((u,v))
        else:
            k=len(p);p.append(not p[u]);E.extend(((u,k),(v,k)))
    return E,p
def walk(E):
    adj=defaultdict(list)
    for i,(u,v) in enumerate(E):
        adj[u].append((v,i));adj[v].append((u,i))
    st=[0];out=[];taken=set()
    while st:
        u=st[-1]
        if adj[u]:
            v,i=adj[u].pop()
            if i not in taken:taken.add(i);st.append(v)
        else:out.append(st.pop())
    assert len(taken)==len(E) and out[0]==out[-1]
    assert Counter(tuple(sorted((u,v))) for u,v in E)==Counter(tuple(sorted((u,v))) for u,v in zip(out,out[1:]))
    return out
for r in range(3,40):
    E,p=pattern(r)
    extras=[(u,u+r//2) for u in range(r//2)] if not r%2 else []
    assert all(p[u]!=p[v] for u,v in E+extras)
    L=r*(r-1)-r*r//4+(r//2 if not r%2 else 0)
    assert len(E+extras)==L and L%2==0
    Q=walk(E+extras)
    assert set(tuple(sorted((u,v))) for u,v in zip(Q,Q[1:]))==set(E)
    assert all(r*(r-1)-s*(r-s)+(r//2 if not r%2 else 0)>=L for s in range(1,r))
print('37 exact Euler/subdivision threshold controls PASS')
rng=Random(20164)
for r in [4,5]:
    E,p=pattern(r);q=len(p);E=set(E)
    deg=[sum(i in e for e in E) for i in range(q)]
    aut=[]
    for base,sub in product(permutations(range(r)),permutations(range(r,q))):
        f=base+sub
        if {tuple(sorted((f[u],f[v]))) for u,v in E}==E:aut.append(f)
    tags=[tuple(i for i in range(r) if (i,z) in E) for z in range(r,q)]
    assert all(len(a)==2 for a in tags)
    for k in range(20):
        n=r+1
        G={e for e in combinations(range(n),2) if rng.random()<(.85 if k%2 else .5)}
        G|={(v,u) for u,v in G}
        simple=sum(all((u,v) in G for u,v in combinations(U,2)) for U in combinations(range(n),r))
        gate=sum(all((U[u],U[v]) in G for u,v in E if v<r) and
                 all((U[u],U[v]) in G for u,v in tags) for U in product(range(n),repeat=r))
        fact=1
        for j in range(1,r+1):fact*=j
        assert gate==fact*simple
        assert len(aut)>0
print('40 literal partial incidence gate controls for r=4,5 PASS')
