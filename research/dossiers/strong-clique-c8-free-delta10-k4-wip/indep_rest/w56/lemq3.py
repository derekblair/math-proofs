import itertools, collections, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from lemq import vecs, lemQ, u
from abs import graphs_on
import networkx as nx
cnt=collections.Counter(); ex={}
for eo in (8,9,10):
    for G in graphs_on(u):
        e=G.number_of_edges(); need=50-e-eo
        cap=[10-G.degree(v) for v in range(u)]
        if need>sum(cap): continue
        for n in vecs(cap,need):
            if lemQ(G,n,3): continue
            # structure: low vertices (n<=2) and graph shape
            low=[v for v in range(u) if n[v]<=2]
            H=G.copy(); H.remove_nodes_from(low)
            maxdeg=max([d for _,d in H.degree()] or [0])
            key=(eo,tuple(sorted(d for _,d in G.degree())),len(low),'matching' if maxdeg<=1 else 'has2path-among-nonlow')
            cnt[key]+=1; ex.setdefault(key,(sorted(G.edges()),n))
for k,v in sorted(cnt.items()): print(k,v,ex[k])
