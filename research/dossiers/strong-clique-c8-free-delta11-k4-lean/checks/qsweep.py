# Sweep: every minimal bad (F,n) of w5 (no U-internal weight-8 cycle, sum n = 47+|F|-eout) x every D (|D|=eout on Q)
import itertools, json, sys, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
src=open('w5.py').read().split("gs=[")[0].replace("eout=int(sys.argv[1]); b0=len(sys.argv)>2","")
exec(src)
from qsat import run
gs=[g for g in graph_atlas_g() if g.number_of_nodes()==5]
m=int(sys.argv[1]) if len(sys.argv)>1 else 2
def canon(F,n):
    best=None
    for p in itertools.permutations(range(5)):
        key=(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in F)), tuple(n[p.index(i)] for i in range(5)))
        if best is None or key<best: best=key
    return best
res=[]; allok=True
for eout in (8,9,10):
    pats=set()
    for g in gs:
        F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in V]
        cap=[min(11,7+dF[x]) for x in V]; need=47+len(F)-eout
        for n in itertools.product(*[range(c+1) for c in cap]):
            if sum(n)==need and not ok(F,n): pats.add(canon(F,n))
    Ds=[sorted(g.edges()) for g in gs if g.number_of_edges()==eout]
    print('eout',eout,'patterns',len(pats),'D types',len(Ds),flush=True)
    for F,n in sorted(pats):
        for D in Ds:
            t=time.time(); r=run(list(F),n,D,m=m)
            res.append(dict(eout=eout,F=F,n=n,D=D,result=r[0],iters=r[1]))
            print(eout,F,n,D,r[0],r[1],round(time.time()-t,1),flush=True)
            if r[0]!='UNSAT': allok=False; print('MODEL',r[2] if len(r)>2 else '')
json.dump(res,open('qsweep_m%d.json'%m,'w'),indent=0)
print('ALL UNSAT' if allok else 'SOME NOT UNSAT', len(res))
