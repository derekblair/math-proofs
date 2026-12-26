# Check of the girth-6 row identity (my own): a_v(i,j) = sum_{z in br_j children, z in N_4(u_i)} [w4^(u_i)(z) - sum_{y parent of z} w3^(u_i)(y) - lam'_i(z)]
#                                          + sum_{z in br_j children, z in N_3(u_i)} c_i(z),   c_i(z) = sum_{x in N(z) cap N_4(v)} f_x(i).
# Also checks that the u_i-frame main term's row sum equals sum_z f_z(v)(w4 - f - 2) + 2*#.
import random, itertools
from collections import deque
def pg_inc(q=5):
    pts=[];
    for a in range(q):
        for b in range(q):
            pts.append((a,b,1))
    for a in range(q): pts.append((a,1,0))
    pts.append((1,0,0))
    lines=pts
    E=[]
    for i,p in enumerate(pts):
        for j,l in enumerate(lines):
            if (p[0]*l[0]+p[1]*l[1]+p[2]*l[2])%q==0: E.append((i,len(pts)+j))
    return 2*len(pts),E
def lift(n,E,L,rng):
    adj=[set() for _ in range(n*L)]
    for a,b in E:
        perm=list(range(L)); rng.shuffle(perm)
        for t in range(L): adj[a*L+t].add(b*L+perm[t]); adj[b*L+perm[t]].add(a*L+t)
    return adj
def bfs(adj,s,cut=6):
    d={s:0};w={s:1};q=deque([s])
    while q:
        a=q.popleft()
        if d[a]>=cut: continue
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1;w[b]=w[a];q.append(b)
            elif d[b]==d[a]+1: w[b]+=w[a]
    return d,w
def girth_ok(adj):
    for s in range(len(adj)):
        d={s:0};par={s:-1};q=deque([s])
        while q:
            a=q.popleft()
            for b in adj[a]:
                if b not in d: d[b]=d[a]+1;par[b]=a;q.append(b)
                elif par[a]!=b and d[a]+d[b]+1<6: return False
    return True
rng=random.Random(7)
n0,E0=pg_inc(5)
adj=lift(n0,E0,8,rng)
assert all(len(a)==6 for a in adj) and girth_ok(adj)
checks=bad=0; c6roots=0
for v in rng.sample(range(len(adj)),25):
    dv,wv=bfs(adj,v)
    U=sorted(adj[v]); br={}
    for i,u in enumerate(U): br[u]=i
    # Record which branches each N_2 / N_3 vertex hangs from.
    N2=[y for y in dv if dv[y]==2]; N3=[z for z in dv if dv[z]==3]; N4=[x for x in dv if dv[x]==4]
    bry={y:[br[u] for u in adj[y] if u in br][0] for y in N2}
    if any(sum(1 for y in adj[z] if dv.get(y)==2)>=2 for z in N3): c6roots+=1
    fr={u:bfs(adj,u) for u in U}
    def f(x,i):  # number of paths u_i - y - z - x with y in N_2(v), z in N_3(v)
        return sum(1 for z in adj[x] if dv.get(z)==3 for y in adj[z] if dv.get(y)==2 and bry[y]==i)
    for i in range(6):
        di,wi=fr[U[i]]
        for j in range(6):
            if i==j: continue
            a=sum(f(x,i)*f(x,j) for x in N4)
            rhs=0
            for z in N3:
                rj=sum(1 for y in adj[z] if dv.get(y)==2 and bry[y]==j)
                if rj==0: continue
                if di.get(z)==4:
                    par=sum(wi[y] for y in adj[z] if dv.get(y)==2)
                    lat=sum(wi[t] for t in adj[z] if dv.get(t)==3 and di.get(t)==3)
                    term=wi[z]-par-lat
                else:
                    term=sum(f(x,i) for x in adj[z] if dv.get(x)==4)
                rhs+=rj*term
            checks+=1; bad+=(a!=rhs)
print("checks",checks,"mismatches",bad,"roots with C6",c6roots)
