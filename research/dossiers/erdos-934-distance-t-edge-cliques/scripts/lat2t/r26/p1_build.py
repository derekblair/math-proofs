# Round 26: try to REALIZE the hard-core profile P1 at a root v, as an explicit graph.
# Since |N5| = 0, B4(v) is all of G, so a realization is a 6-regular girth->=6 graph on 433 vertices with 1299 edges whose
# profile at v is exactly P1. If one is found, no local (single-root) ILP can kill P1, and the obstruction must be global.
# The global condition (G is a 4-clique of L(G)^4) is then checked at every root:
#   for every root r and every edge ab with d(r,a) = d(r,b) = 4, both ends' branch sets must cover all 6 neighbours of r,
#   and no edge may have both ends at distance >= 5.
# Steps:
#   (1) MILP for the support counts, with the V2/V4 part fixed to 6 V2 on Q0 = {0,1} and 12 V4 forming K6 minus a PM;
#   (2) a random N4-internal graph with the class edge counts and girth >= 6;
#   (3) greedy random N3-N4 incidences, adding y-x only when the current d(y,x) >= 5 (this keeps girth >= 6).
import itertools, random, sys, numpy as np, networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds
from collections import deque, Counter
B=range(6); T=list(itertools.combinations(B,3)); Q=list(itertools.combinations(B,2)); Q0=(0,1)
comp=lambda t: tuple(sorted(set(B)-set(t)))
LKST={0:0,1:4,2:7,3:9,4:10,5:10,6:12}
def counts(seed,aconf):
    rnd=np.random.default_rng(seed)
    var={}
    def V(k):
        if k not in var: var[k]=len(var)
        return var[k]
    for t in T: V(('n',t))
    for q in Q: V(('b',q)); V(('c',q))
    for t in T:
        for q in Q:
            if set(q)<=set(t): V(('h',t,q))
    for t in T:
        if t<comp(t): V(('g',t))
    R=[];lo=[];hi=[]
    def add(cs,l,h):
        r=np.zeros(len(var))
        for k,c in cs: r[var[k]]+=c
        R.append(r);lo.append(l);hi.append(h)
    a={q:aconf.get(q,0) for q in Q}
    add([(('n',t),1) for t in T],222,222); add([(('b',q),1) for q in Q],18,18)
    for i in B:
        base=sum(a[q] for q in Q if i in q)
        add([(('n',t),1) for t in T if i in t]+[(('b',q),1) for q in Q if i not in q],125-base,125-base)
    for t in T:
        g=('g',min(t,comp(t)))
        add([(('n',t),3),(g,-1)]+[(('h',t,q),-1) for q in Q if set(q)<=set(t)],0,0)
    for q in Q:
        add([(('b',q),2),(('c',q),-1)]+[(('h',t,q),-1) for t in T if set(q)<=set(t)],0,0)
        add([(('c',q),1)],4*a[q],4*a[q]); add([(('b',q),1)],LKST[a[q]],np.inf)
    add([(k,1) for k in var if k[0]=='g'],327,327); add([(k,1) for k in var if k[0]=='h'],12,12)
    c=rnd.random(len(var))*0.01
    res=milp(c,constraints=LinearConstraint(np.array(R),lo,hi),integrality=np.ones(len(var)),bounds=Bounds(0,np.inf),options={'time_limit':30})
    if res.x is None: return None
    x=np.round(res.x).astype(int); inv={i:k for k,i in var.items()}
    sol={inv[i]:int(x[i]) for i in range(len(x)) if x[i]}; sol['aconf']=a; return sol
def build(sol,seed):
    rnd=random.Random(seed); G=nx.Graph(); v='v'
    U=[('u',i) for i in B]; Z=[('z',i,a) for i in B for a in range(5)]; Y=[('y',i,a,b) for i in B for a in range(5) for b in range(5)]
    for i in B:
        G.add_edge(v,('u',i))
        for a in range(5):
            G.add_edge(('u',i),('z',i,a))
            for b in range(5): G.add_edge(('z',i,a),('y',i,a,b))
    def okadd(a,b,maxd=5):
        if G.has_edge(a,b) or a==b: return False
        if a not in G or b not in G: return True
        try: return nx.shortest_path_length(G,a,b)>=maxd
        except nx.NetworkXNoPath: return True
    sup={}; X=[]; V2c={}; V4c={}
    for q,cnt in sol['aconf'].items():
        V2c[q]=[]
        for j in range(cnt): x=('x2',q,j); sup[x]=set(q); X.append(x); V2c[q].append(x)
    eb=[]
    for q,cnt in ((k[1],c) for k,c in sol.items() if k[0]=='b'):
        V4c[q]=[]
        for j in range(cnt): x=('x4',q,j); sup[x]=set(B)-set(q); X.append(x); V4c[q].append(x)
    cls={}
    for t,cnt in ((k[1],c) for k,c in sol.items() if k[0]=='n'):
        cls[t]=[]
        for j in range(cnt): x=('x3',t,j); sup[x]=set(t); X.append(x); cls[t].append(x)
    for x in X: G.add_node(x)
    need4={x:2 for q in V4c for x in V4c[q]}
    for q in V2c:
        for x in V2c[q]:
            cand=V4c.get(q,[])[:]; rnd.shuffle(cand); cand.sort(key=lambda y:-need4[y]); k=0
            for y in cand:
                if k==4: break
                if need4[y]>0 and okadd(x,y): G.add_edge(x,y); need4[y]-=1; k+=1
            if k<4: return None,'v2'
    eb=[x for q in V4c for x in V4c[q] for _ in range(need4[x])]
    need=Counter({x:3 for t in cls for x in cls[t]})
    # V4b - T edges
    for x in eb:
        q=tuple(sorted(set(B)-sup[x]))
        cand=[y for t in cls for y in cls[t] if set(q)<=set(t) and need[y]>0]
        rnd.shuffle(cand)
        for y in cand:
            if okadd(x,y): G.add_edge(x,y); need[y]-=1; break
        else: return None,'h'
    # T - T^c edges (girth via the distance check)
    for t in cls:
        if t>comp(t): continue
        A=[x for x in cls[t] for _ in range(need[x])]; Bc=[x for x in cls.get(comp(t),[]) for _ in range(need[x])]
        if len(A)!=len(Bc): return None,'g'
        for tries in range(200):
            rnd.shuffle(Bc); ok=True; added=[]
            for a,b in zip(A,Bc):
                if okadd(a,b): G.add_edge(a,b); added.append((a,b))
                else: ok=False; break
            if ok: break
            G.remove_edges_from(added)
        else: return None,'g2'
    # N3-N4 incidences: each x gets one y per branch of its support; each y gets 5 children
    slots={y:5 for y in Y}; order=X[:]; rnd.shuffle(order)
    for x in order:
        for i in sorted(sup[x]):
            cand=[y for y in Y if y[1]==i and slots[y]>0]; rnd.shuffle(cand)
            for y in cand:
                if okadd(x,y): G.add_edge(x,y); slots[y]-=1; break
            else: return None,'inc'
    return G,'ok'
def verify(G):
    degs=Counter(dict(G.degree()).values()); gi=nx.girth(G)
    D=dict(nx.all_pairs_shortest_path_length(G)); viol=0; badroots=0; ecc=max(max(d.values()) for d in D.values())
    for r in G:
        Nr=list(G[r]); bad=False
        for a,b in G.edges():
            if D[r][a]==4 and D[r][b]==4:
                Sa={u for u in Nr if D[u][a]==3}; Sb={u for u in Nr if D[u][b]==3}
                if len(Sa|Sb)<6: viol+=1; bad=True
            if D[r][a]>=5 and D[r][b]>=5: viol+=1; bad=True
        badroots+=bad
    return degs,gi,ecc,viol,badroots
if __name__=="__main__":
    CONF=[{(0,1):6},{(0,1):3,(2,3):3},{(0,1):3,(0,2):3},{(0,1):4,(2,3):2},{(0,1):4,(0,2):2},{(0,1):5,(2,3):1},{(0,1):5,(0,2):1}]
    for seed in range(int(sys.argv[1]) if len(sys.argv)>1 else 20):
        sol=counts(seed,CONF[seed%len(CONF)])
        if sol is None: print("seed",seed,CONF[seed%len(CONF)],"MILP infeasible"); continue
        G,st=build(sol,seed)
        if G is None: print("seed",seed,"build failed at",st,flush=True); continue
        print("seed",seed,"BUILT: n",G.number_of_nodes(),"m",G.number_of_edges(),flush=True)
        print("  verify (degree dist, girth, diameter, violating (root, edge) pairs, bad roots):",verify(G),flush=True)
        break
