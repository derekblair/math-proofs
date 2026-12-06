# Lemma QH (refined), native, Neon review pending. Q = 7-vertex C-graph component of H−U in cell (4,3), G[Q] ⊇ C[Q].
# (a) an outside vertex v has N_Q(v) Ham-free (no two joined by a Hamilton path of C[Q]); A = max Ham-free size.
# (b) a C-edge xa, x ∈ U, a ∈ W (singleton comp), needs S=N_Q(x), T=N_Q(a): Ham-free, S∪T a vertex cover of C[Q],
#     and no p∈S, p'∈T, p≠p', joined by a 6-vertex path of C[Q] (x a p' ... p x is a C8).
# If no (S,T) as in (b) exists, no x ∈ U has a W-neighbour, so n_x ≤ A for all x; then (Q,F) is closed whenever every
# abstraction-bad minimal vector m of F at e = e(Q) has max(m) > A (a counterexample's n dominates some bad m).
# (Extra G-edges inside Q only add Hamilton/6-paths, so using C[Q] paths is the weak = safe direction.)
import itertools, json, networkx as nx, sys
sys.argv=['x','0','0']; exec(open('cells43.py').read().split("lo,hi=int")[0])
def paths_k(g,k):
    P=set()
    for p in itertools.permutations(g.nodes(),k):
        if p[0]<p[-1] and all(g.has_edge(p[i],p[i+1]) for i in range(k-1)): P.add(frozenset((p[0],p[-1])))
    return P
def analyse(cq):
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(cq)
    H=paths_k(g,7); P6=paths_k(g,6); V=range(7)
    free=[frozenset(S) for r in range(0,8) for S in itertools.combinations(V,r)
          if all(frozenset(pq) not in H for pq in itertools.combinations(S,2))]
    A=max(len(S) for S in free)
    cover=lambda X: all(a in X or b in X for a,b in cq)
    pairOK=False
    for S in free:
        for T in free:
            if not cover(S|T): continue
            if any(p!=q and frozenset((p,q)) in P6 for p in S for q in T): continue
            pairOK=True; break
        if pairOK: break
    return A,pairOK
def badvecsF(eout):
    out={}
    for g in gs:
        if g.number_of_nodes()!=u: continue
        F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in range(u)]
        cap=[min(D,D-(u-1)+dF[x]) for x in range(u)]
        need=7*(D-3)+1-(u*(u-1)//2-len(F))-eout
        if sum(cap)<need: continue
        def rec(i,rem,cur):
            if i==u:
                if rem==0 and not okv(F,cur): out.setdefault(json.dumps(sorted(F)),[]).append(cur)
                return
            lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
            for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
        rec(0,max(need,0),[])
    return out
BV={e:badvecsF(e) for e in range(12,18)}
closed=[]; openjobs=[]
for name,q,cq in Qs:
    e=len(cq)
    if q==7:
        A,pairOK=analyse(cq)
    else: A,pairOK=None,True
    for Fk,vecs in BV[e].items():
        F=[list(x) for x in json.loads(Fk)]
        if not pairOK and all(max(m)>A for m in vecs): closed.append((name,F,A))
        else: openjobs.append((name,F))
print('closed jobs',len(closed),'open jobs',len(openjobs))
json.dump({'closed':closed,'open':openjobs},open('qfilter43b.json','w'))
