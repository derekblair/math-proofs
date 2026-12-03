# real-graph ground truth for gen43 soundness (native): sample actual graphs satisfying the cell hypotheses
# (C strong clique in G, G C8-free, Q = C-component of C-U with C[Q]=cq, W singletons), compute n, require gen43 OPEN.
import itertools, random, sys
SEED=int(sys.argv[1]); TARGET=int(sys.argv[2])
import networkx as nx
import genU; genU.NU=5
from genU import check, QD
import json
RES=[(1+max(max(e) for e in j['CQ']),[tuple(e) for e in j['CQ']]) for j in map(json.loads,open('cells_w5.jsonl'))] if len(sys.argv)>3 else None
random.seed(SEED)
def has_c8(adj,N):
    for s in range(N):
        stack=[(s,[s])]
        while stack:
            v,p=stack.pop()
            if len(p)==8:
                if s in adj[v]: return True
                continue
            for w in adj[v]:
                if w>s and w not in p: stack.append((w,p+[w]))
    return False
Qlist=[(5,[(0,1),(1,2),(2,3),(3,4),(0,4),(0,2)]),(5,list(itertools.combinations(range(5),2))[:8]),(4,list(itertools.combinations(range(4),2))),(3,[(0,1),(1,2)]),(3,[(0,1),(0,2),(1,2)]),(4,[(0,1),(1,2),(2,3),(0,3)]),(4,[(0,1),(0,2),(0,3)]),(2,[(0,1)])]
Fs=[[(0,1),(0,2),(1,2)],[(1,3),(2,3),(3,4)],[(0,1),(1,2),(2,3),(3,4)],[],[(0,4),(1,4),(2,4),(3,4)]]
SN=[]; TIGHT=[0]; found=0; bad=0; tries=0
while found<TARGET:
    tries+=1
    q,cq=random.choice(Qlist) if not RES else random.choice(RES); F=random.choice(Fs); w=random.randint(1,6 if RES else 12); pW=random.choice([0.1,0.2,0.3]); pG=random.choice([0.02,0.05,0.1])
    U=list(range(5)); Q=list(range(5,5+q)); W=list(range(5+q,5+q+w)); N=5+q+w
    GU=[e for e in itertools.combinations(U,2) if e not in F]
    C=set((a+5,b+5) for a,b in cq)
    C|=set(e for e in GU if random.random()<0.7)
    for t in W:
        for u in U:
            if random.random()<pW: C.add((u,t))
    for a in Q:
        for u in U:
            if random.random()<(0.06 if RES else 0.25): C.add((u,a))
    G=set(C)|set(GU)
    others=[(a,b) for a,b in itertools.combinations(range(N),2) if (a,b) not in G and not (a<5 and b<5)
            and not (a in W and b in W and False)]
    for e in others:
        if random.random()<pG: G.add(e)
    # W singleton in C-U: no C-edges W-Q, W-W (true by construction); Q connected in C (cq connected)
    adj={v:set() for v in range(N)}
    for a,b in G: adj[a].add(b); adj[b].add(a)
    if any(len(adj[v])>10 for v in range(N)): continue
    Cl=list(C); ok=True
    for (a,b),(c,d) in itertools.combinations(Cl,2):
        if len({a,b,c,d})<4: continue
        if not (c in adj[a] or d in adj[a] or c in adj[b] or d in adj[b]): ok=False; break
    if not ok or has_c8(adj,N): continue
    n=[sum(1 for (a,b) in C if (a==u and b>=5) or (b==u and a>=5)) for u in U]
    found+=1; SN.append(sum(n))
    res=check(F,n,q,cq)
    for i in range(5):
        n2=list(n); n2[i]+=1
        if check(F,n2,q,cq) is None: TIGHT[0]+=1
    if res is None: bad+=1; print('UNSOUND',F,n,q,cq,sorted(G),sorted(C),flush=True)
import collections; print(sorted(collections.Counter(SN).items())); print('n+e_i closed by gen43',TIGHT[0]); print('graphs',found,'tries',tries,'gen43 wrongly closed',bad)
