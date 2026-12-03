import itertools, collections
from abs import graphs_on, cycles, closed
from lemq import vecs, lemQ, u
import sys
for thr in (3,2):
  for eo in (8,9,10):
    tot=0; resid=[]; plainonly=0
    for G in graphs_on(u):
        e=G.number_of_edges(); need=50-e-eo
        cap=[10-G.degree(v) for v in range(u)]
        if need>sum(cap): continue
        F={p for p in itertools.combinations(range(u),2) if not G.has_edge(*p)}
        cl=cycles(u,F)
        for n in vecs(cap,need):
            tot+=1
            if lemQ(G,n,thr): continue
            if closed(n,cl): plainonly+=1; continue
            resid.append((tuple(sorted(G.edges())),n))
    print("thr",thr,"e_out",eo,"vectors",tot,"not LemmaQ but plain-abstraction-closed",plainonly,"RESIDUAL (plain+LemQ)",len(resid), resid[:5])
