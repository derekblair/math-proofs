# My own check of Lemma R8.2a (ID), written from the definitions in R8.md §2; I did not reuse agy's code.
import random, itertools, sys
from fractions import Fraction as F
from collections import deque
y=[F(0),F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(1)]
def bfs(adj,s):
    d={s:0};q=deque([s])
    while q:
        a=q.popleft()
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1;q.append(b)
    return d
def check(adjG,Hset,v,gam):
    n=len(adjG); d=bfs(adjG,v); INF=99
    dist=lambda x:d.get(x,INF)
    w={v:1}
    for x in sorted(d,key=d.get):
        if x==v: continue
        w[x]=sum(w[p] for p in adjG[x] if dist(p)==dist(x)-1)
    H=lambda a,b:(min(a,b),max(a,b)) in Hset
    degH=lambda x:sum(1 for b in adjG[x] if H(x,b))
    assert degH(v)==6 and len(adjG[v])==6
    N={r:[x for x in d if d[x]==r] for r in range(1,4)}
    p=lambda x:sum(1 for b in adjG[x] if dist(b)==dist(x)-1)
    lat=lambda x:sum(1 for b in adjG[x] if dist(b)==dist(x))
    dG=lambda x:6-len(adjG[x])
    ell=lambda x:(p(x)-1)+lat(x)+dG(x)
    ellt=lambda x:(p(x)-1)+F(lat(x),2)+dG(x)
    C=lambda r:sum(w[x]-1 for x in N[r])
    L1=43*sum(lat(x) for x in N[1])+F(87,2)*sum(dG(x) for x in N[1])
    L2=5*C(2)+F(15,2)*sum(w[x]*ell(x) for x in N[2])+sum(ellt(x) for x in N[2])
    L3=5*(1-gam)*C(3)+sum(((F(1,2)+gam)*w[x]-gam)*ell(x)+ellt(x) for x in N[3])
    def Dr(r):
        c=0
        for x in N[r]:
            for b in adjG[x]:
                if not H(x,b):
                    if dist(b)==r+1: c+=1
                    elif dist(b)==r: c+=F(1,2)
        return c
    E3_34=sum(1 for x in N[3] for b in adjG[x] if dist(b)==4 and not H(x,b))
    E3_33=sum(F(1,2) for x in N[3] for b in adjG[x] if dist(b)==3 and not H(x,b))
    Dnon=Dr(1)+Dr(2)+E3_33+(1-gam)*E3_34
    # far part
    far=[x for x in range(n) if dist(x)>=4]
    nb1=list(adjG[v])
    dv={u:bfs(adjG,u) for u in nb1}
    def kk(x):
        if dist(x)!=4: return 0
        return sum(1 for u in nb1 if dv[u].get(x,INF)==3)
    K={x:kk(x) for x in far}
    SF2=0
    for x in far:
        for b in adjG[x]:
            if b>x and dist(b)>=4 and H(x,b): SF2+=y[K[x]]+y[K[b]]-1
    S4=SF2
    for x in far:
        if dist(x)!=4: continue
        k=K[x]; m=sum(1 for b in adjG[x] if dist(b)==3 and H(x,b))
        s=F(k,2)+gam*max(0,k-m)-y[k]*(6-m)
        ov=F(w[x]-k,2)+gam*((w[x]-m)-max(0,k-m))
        S4+=s+ov+y[k]*(6-degH(x))
    rhs=L1+L2+L3+Dnon+S4
    return 1311-len(Hset), rhs
def randgraph(n,pE,rng):
    adj=[set() for _ in range(n)]
    pairs=list(itertools.combinations(range(n),2)); rng.shuffle(pairs)
    for a,b in pairs:
        if len(adj[a])<6 and len(adj[b])<6 and rng.random()<pE: adj[a].add(b);adj[b].add(a)
    return adj
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
ok=bad=0
for trial in range(400):
    n=rng.choice([20,40,80,150,300]); adj=randgraph(n,rng.choice([0.05,0.3,1.0]),rng)
    vs=[x for x in range(n) if len(adj[x])==6]
    if not vs: continue
    v=rng.choice(vs)
    E=[(a,b) for a in range(n) for b in adj[a] if a<b]
    ph=rng.choice([1.0,0.8,0.5])
    Hs={e for e in E if v in e or rng.random()<ph}
    for gam in (F(5,8),F(1),F(3,4)):
        l,r=check(adj,Hs,v,gam)
        if l==r: ok+=1
        else:
            bad+=1
            if bad<5: print("MISMATCH",n,gam,l,r,float(l-r))
print("ok",ok,"bad",bad)
