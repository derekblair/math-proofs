# Lemma Conn (native, Neon review pending), (4,3), 7-vertex Q. S_x = N_Q(x) ⊆ G-nbrs of x in Q.
# (a) S_x Ham-free. (b) xy ∈ G[U] (not in F): no p ∈ S_x, p′ ∈ S_y, p ≠ p′, joined by a 6-vertex C[Q]-path (x p … p′ y x).
# (c) xy ∈ F with min(m_x,m_y) ≥ 8 (sharp lemma: ≥ 6 common neighbours, one off any 5-vertex path): no p ≠ p′ joined by
#     a 5-vertex path (x p … p′ y c x).
# (d) n_x ≤ |S_x| unless S_x has an admissible T (QH(b)). (e) Σ_x |S_x| ≤ spare(Q).
# Closed if for every bad minimal m no (S_x) satisfies (a)–(e).
import json,sys,itertools,math
exec(open('slot43.py').read().split("res=[];cache={}")[0])
import networkx as nx
def run(name,cq,F,vecs):
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(cq)
    P6=paths_k(g,6); P5=paths_k(g,5)
    t,spare=tdata(cq)
    Fs={tuple(sorted(e)) for e in F}
    free=list(t)
    def bad(S,T,P): return any(p!=q and frozenset((p,q)) in P for p in S for q in T)
    for m in vecs:
        cands=[[S for S in free if len(S)>=m[x] or t[S]<math.inf] for x in range(4)]
        def rec(i,ch,tot):
            if tot>spare: return False
            if i==4: return True
            for S in cands[i]:
                ok=True
                for j in range(i):
                    e=(j,i)
                    if e not in Fs: P=P6
                    elif min(m[i],m[j])>=8: P=P5
                    else: continue
                    if bad(S,ch[j],P): ok=False;break
                if ok and rec(i+1,ch+[S],tot+len(S)): return True
            return False
        if rec(0,[],0): return 'open'
    return 'closed'
res=[]
for name,F in d['open']:
    q,cq=QD[name]
    if q!=7: res.append((name,F,'skip')); continue
    vecs=BV[len(cq)][json.dumps(sorted(tuple(x) for x in F))]
    res.append((name,F,run(name,cq,F,vecs)))
import collections; print(collections.Counter(r[2] for r in res)); json.dump(res,open('conn43.json','w'))
