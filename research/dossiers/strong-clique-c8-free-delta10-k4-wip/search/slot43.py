# Lemma Slot (native, Neon review pending), (4,3) with 7-vertex Q, refines QH. Spare(Q) = Σ_v (Δ − deg_C[Q] v) bounds
# the G-edges from outside into Q. x ∈ U with S = N_Q(x) (Ham-free) and n_x C-neighbours outside U has ≥ n_x − |S|
# W-neighbours a, each with T = N_Q(a), (S,T) admissible, so |T| ≥ t(S). f(n) = min_S |S| + (n−|S|)·t(S) (n ≤ |S|: |S|).
# Incidences ≥ Σ_x |S_x| + max(max_x w_x, ⌈Σ_x w_x / 4⌉) (a ∈ W sees ≤ 4 vertices of U). Bound used:
# g(m) = min over choices of S_x. Closed if g(m) > Spare for every bad minimal m (a counterexample n dominates one; f is monotone).
import json,sys,itertools,math
sys.argv=['x','0','0']; exec(open('qfilter43b.py').read().split("BV={e:")[0])
BV={e:badvecsF(e) for e in range(12,18)}
d=json.load(open('qfilter43b.json')); QD={n:(q,cq) for n,q,cq in Qs}
def tdata(cq):
    import networkx as nx
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(cq)
    H=paths_k(g,7); P6=paths_k(g,6)
    free=[frozenset(S) for r in range(8) for S in itertools.combinations(range(7),r) if all(frozenset(p) not in H for p in itertools.combinations(S,2))]
    cov=lambda X: all(a in X or b in X for a,b in cq)
    t={}
    for S in free:
        best=math.inf
        for T in free:
            if cov(S|T) and not any(p!=q and frozenset((p,q)) in P6 for p in S for q in T): best=min(best,len(T))
        t[S]=best
    spare=sum(10-g.degree(v) for v in range(7))
    return t,spare
res=[];cache={}
for name,F in d['open']:
    q,cq=QD[name]
    if q!=7: res.append((name,F,'skip')); continue
    if name not in cache: cache[name]=tdata(cq)
    t,spare=cache[name]
    opts=sorted({(len(S),t[S]) for S in t})
    vecs=BV[len(cq)][json.dumps(sorted(tuple(x) for x in F))]
    closedall=True
    for m in vecs:
        best=math.inf
        for ch in itertools.product(opts,repeat=4):
            ws=[];own=0;ok=True
            for (s,tt),n in zip(ch,m):
                own+=min(s,n); w=0 if n<=s else (n-s)*tt
                if w==math.inf: ok=False;break
                ws.append(w)
            if not ok: continue
            best=min(best,own+max(max(ws),math.ceil(sum(ws)/4)))
        if best<=spare: closedall=False;break
    res.append((name,F,'closed' if closedall else 'open',spare))
import collections; print(collections.Counter(r[2] for r in res))
json.dump(res,open('slot43.json','w'))
