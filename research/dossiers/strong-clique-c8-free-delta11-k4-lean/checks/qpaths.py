# Lemma Q support: Q-path facts for every graph D on 5 vertices with >= 8 edges.
import itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
def paths(D,p,q,k):
    for mid in itertools.permutations([v for v in range(5) if v not in (p,q)],k-2):
        seq=(p,)+mid+(q,)
        if all(D.has_edge(seq[i],seq[i+1]) for i in range(k-1)): return True
    return False
ok=True
for D in [g for g in graph_atlas_g() if g.number_of_nodes()==5 and g.number_of_edges()>=8]:
    nonham=[(p,q) for p,q in itertools.combinations(range(5),2) if not paths(D,p,q,5)]
    p34=all(paths(D,p,q,3) and paths(D,p,q,4) for p,q in itertools.permutations(range(5),2))
    deg2=[w for w in range(5) if D.degree(w)==2]
    expect=[tuple(sorted(D.neighbors(w))) for w in deg2]
    print(D.number_of_edges(),sorted(D.edges()),'P3&P4 all pairs:',p34,'non-Ham pairs:',nonham,'expected:',expect)
    ok&= p34 and sorted(nonham)==sorted(expect)
    # Lemma H: any S,T of size>=3 -> p in S, q in T, p!=q, Ham path
    for S in [s for k in (3,4,5) for s in itertools.combinations(range(5),k)]:
        for T in [s for k in (3,4,5) for s in itertools.combinations(range(5),k)]:
            if not any(p!=q and paths(D,p,q,5) for p in S for q in T): ok=False; print('H fail',S,T)
print('ALL OK' if ok else 'FAIL')
