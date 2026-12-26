# Round 20 (my own code): empirical checks of the generic-graph lemmas used by neon28's R10 (R10.3.1-2, R10.4.1-2)
# on 6-regular girth-6 graphs (random lifts of the PG(2,5) incidence graph). These lemmas need only girth >= 6,
# so a counterexample here would refute them; passing is evidence, not proof.
import random, sys
from collections import deque
from rowid6 import pg_inc, lift, girth_ok
def bfs(adj,s,cut=5):
    d={s:0};w={s:1};q=deque([s])
    while q:
        a=q.popleft()
        if d[a]>=cut: continue
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1;w[b]=w[a];q.append(b)
            elif d[b]==d[a]+1: w[b]+=w[a]
    return d,w
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 3)
n0,E0=pg_inc(5); adj=lift(n0,E0,6,rng); assert all(len(a)==6 for a in adj) and girth_ok(adj)
N=len(adj); B={v:bfs(adj,v) for v in range(N)}
def p3(u,x):  # number of parents of x (at distance 3 from u) in N_2(u)
    d=B[u][0]; return sum(1 for y in adj[x] if d.get(y)==2)
def fvec(v,x):  # f_x^{(v)}(u) for each neighbour u of v: geodesic v-u-..-x count
    return {u:(B[u][1].get(x,0) if B[u][0].get(x)==3 else 0) for u in adj[v]}
cp={u:{2:0,3:0} for u in range(N)}
for u in range(N):
    d=B[u][0]
    for z in d:
        if d[z]==3:
            p=p3(u,z)
            if p>=2: cp[u][min(p,3)]+=1
C3=lambda u: cp[u][2]+2*cp[u][3]
bad=dict(fle=0,Ei=0,Xr_point=0,ind=0); X={2:0,3:0}
for v in range(N):
    d,w=B[v]
    for x in d:
        if d[x]!=4: continue
        f=fvec(v,x)
        assert sum(f.values())==w[x]
        for u,fx in f.items():
            if fx>=1 and fx>p3(u,x): bad['fle']+=1        # R10.3.1: f_x(i) <= p3^{(u_i)}(x)
            if fx>=2:
                X[min(fx,3)]+=1
                if p3(u,x)!=fx: bad['Xr_point']+=1        # R10.4.2: f = r => p3^{(u)}(x) = r exactly
    for u in adj[v]:                                       # R10.3.2: E_i(v) <= C3(u_i)
        Ei=sum(max(0,fvec(v,x)[u]-1) for x in d if d[x]==4)
        if Ei>C3(u): bad['Ei']+=1
for a in range(8):
    for b in range(8):
        if (1 if a+b>=1 else 0) < a+b-a*b-max(0,a-1)-max(0,b-1): bad['ind']+=1
S={r:sum(cp[u][r] for u in range(N)) for r in (2,3)}
print("n",N,"bad",bad,"sum X2",X[2],"<= 4*sum cp2",4*S[2],"| sum X3",X[3],"<= 3*sum cp3",3*S[3])
print("OK" if not any(bad.values()) and X[2]<=4*S[2] and X[3]<=3*S[3] else "FAIL")
