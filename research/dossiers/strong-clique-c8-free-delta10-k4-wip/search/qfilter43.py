# Hand-closure filter for cell (4,3) with a 7-vertex component Q (native, Neon review pending).
# Lemma QH: let A(Q) = max |S|, S ⊆ V(Q), no two vertices of S joined by a Hamilton path of C[Q] (any outside vertex has
# its Q-neighbourhood in such an S, else C8), tau = vertex cover number of C[Q].  For x in U with a C-neighbour a in W,
# N_Q(x) ∪ N_Q(a) covers C[Q], so 2A >= tau.  Hence if 2A < tau, every x in U has n_x <= A; if moreover A < min n_x
# over all abstraction-bad vectors for e = e(Q), the pair (Q, every bad F) is closed.
import itertools, json, networkx as nx, sys
from networkx.generators.atlas import graph_atlas_g
sys.argv=['x','0','0']; exec(open('cells43.py').read().split("lo,hi=int")[0])
def hampaths(g):
    V=list(g.nodes()); H=set()
    for p in itertools.permutations(V):
        if all(g.has_edge(p[i],p[i+1]) for i in range(len(p)-1)): H.add(frozenset((p[0],p[-1])))
    return H
def A(g,H):
    V=list(g.nodes()); best=0
    for r in range(1,len(V)+1):
        for S in itertools.combinations(V,r):
            if all(frozenset(pq) not in H for pq in itertools.combinations(S,2)): best=r; break
    return best
def tau(g):
    V=list(g.nodes())
    for r in range(len(V)+1):
        for S in itertools.combinations(V,r):
            if all(a in S or b in S for a,b in g.edges()): return r
minn={}
for e in range(12,18):
    vs=[]
    for g in gs:
        if g.number_of_nodes()!=4: continue
    minn[e]=None
# min n over bad vectors per e (recompute)
def badvecs(eout):
    out=[]
    for g in gs:
        if g.number_of_nodes()!=u: continue
        F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in range(u)]
        cap=[min(D,D-(u-1)+dF[x]) for x in range(u)]
        need=7*(D-3)+1-(u*(u-1)//2-len(F))-eout
        if sum(cap)<need: continue
        def rec(i,rem,cur):
            if i==u:
                if rem==0 and not okv(F,cur): out.append(cur)
                return
            lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
            for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
        rec(0,max(need,0),[])
    return out
for e in range(12,18): minn[e]=min(min(v) for v in badvecs(e))
print('min n over bad vectors',minn)
res={'closed':[], 'open':[]}
for name,q,cq in Qs:
    if q!=7: res['open'].append(name); continue
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(cq)
    H=hampaths(g); a=A(g,H); t=tau(g); e=len(cq)
    (res['closed'] if (2*a<t and a<minn[e]) else res['open']).append(name)
print('closed',len(res['closed']),'open',len(res['open']))
json.dump(res,open('qfilter43.json','w'))
