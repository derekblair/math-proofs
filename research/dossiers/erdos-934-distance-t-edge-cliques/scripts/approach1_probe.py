# Exact probe of an FP-style transfer at t=3 on O4, truncated Witt W, PG(2,q) incidence graphs.
# For a root v (max H-degree): in-layer (C_{2t+1}) edges I_v = E_H(N_t) ; Ore-type parameter
#   s3(e) = #walks of length 2 leaving e = sum_{z in N(a)-b}(deg z) + sum_{z in N(b)-a}(deg z)
# in G versus in G_v := G[N_{>=t-1}(v)] (the part still needed to witness closeness among I_v when t=3).
import graphs as g
def s3(adj,a,b,keep=None):
    ok=(lambda z:True) if keep is None else (lambda z:z in keep)
    tot=0
    for x,o in ((a,b),(b,a)):
        for z in adj[x]:
            if z==o or not ok(z): continue
            tot+=sum(1 for y in adj[z] if ok(y))
    return tot
def probe(name,adj,t=3):
    E=g.edges_of(adj); Delta=max(map(len,adj)); v=0
    D=g.bfs(adj,[v]); I=[(a,b) for a,b in E if D[a]==D[b]==t]
    keep={x for x in range(len(adj)) if D[x]>=t-1}
    # is I_v still a t-clique inside G_v?
    sub=[set(y for y in adj[x] if y in keep) if x in keep else set() for x in range(len(adj))]
    still=g.is_tclique(sub,I,t)
    r=[(s3(adj,a,b),s3(adj,a,b,keep)) for a,b in I]
    if not r: print(f"{name}: |E|={len(E)} |E|/Δ^3={len(E)/Delta**3:.4f} I_v empty (no odd closed walks of length 2t+1 through v)"); return
    full=sum(x for x,_ in r)/len(r); red=sum(x-y for x,y in r)/len(r)
    import itertools
    print(f"{name}: Δ={Delta} |E|={len(E)} |E|/Δ^3={len(E)/Delta**3:.4f}  |I_v|={len(I)} |I_v|/Δ^3={len(I)/Delta**3:.4f} "
          f"frac={len(I)/len(E):.3f}  I_v t-clique in G_v: {still}  avg s3={full:.1f} (2Δ(Δ-1)={2*Delta*(Delta-1)}) avg reduction={red:.2f} ratio={red/full:.4f}")
probe('O4',g.kneser(7,3))
probe('W',g.witt_truncated())
for q in (2,3,5,7): probe(f'PG(2,{q})',g.pg2_incidence(q))
