import random, sys, graphs as g
from stab_audit import audit
def rand_graph(n,Delta,p,rng):
    adj=[set() for _ in range(n)]
    pairs=[(a,b) for a in range(n) for b in range(a+1,n)]; rng.shuffle(pairs)
    for a,b in pairs:
        if rng.random()<p and len(adj[a])<Delta and len(adj[b])<Delta: adj[a].add(b); adj[b].add(a)
    return adj
def greedy_clique(adj,t,rng,start=None):
    E=list(g.edges_of(adj)); rng.shuffle(E)
    D={x:g.bfs(adj,[x]) for x in range(len(adj))}
    H=[]
    for (a,b) in E:
        if all(min(D[a][c],D[a][d],D[b][c],D[b][d])<=t-1 for (c,d) in H): H.append((a,b))
    return H
if __name__!="__main__": raise ImportError
seed=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(seed); cnt=0; worst=None
for it in range(N):
    t=rng.choice([2,3,3,3,4]); n=rng.randint(8,26); Delta=rng.randint(2,6)
    kind=rng.random()
    if kind<0.15:
        adj=g.kneser(7,3); t=3
    elif kind<0.2:
        q=rng.choice([2,3]); adj=g.pg2_incidence(q); t=3
    else:
        adj=rand_graph(n,Delta,rng.uniform(0.2,0.9),rng)
    H=greedy_clique(adj,t,rng)
    if kind<0.2:
        H=[e for e in H if rng.random()<0.85]
    if not H: continue
    if not g.is_tclique(adj,H,t): raise SystemExit('bad clique')
    for r in audit(adj,set(H),t):
        cnt+=1
        if worst is None or r['slack']<worst: worst=r['slack']
print('seed',seed,'root audits',cnt,'min slack',worst,'NO VIOLATION')
