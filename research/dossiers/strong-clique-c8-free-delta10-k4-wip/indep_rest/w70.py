# own enumeration of (7,0) vectors left open by the weight-8 / SDR abstraction
import itertools, networkx as nx, sys
from networkx.generators.atlas import graph_atlas_g
def hall(v):
    v=sorted(v); return all(x>=i+1 for i,x in enumerate(v))
pairs=[(a,b) for a in range(7) for b in range(a+1,7)]
def closes(adjU,n,Fset,r_fn):
    # cycle in K_U (k vertices, k>=3? k>=2?) cost: G-edge 1, F-edge 2 (with realizer). weight 8 and realizers SDR
    for k in range(3,8):
        for sub in itertools.combinations(range(7),k):
            first=sub[0]
            for perm in itertools.permutations(sub[1:]):
                if perm[0]>perm[-1]: continue
                seq=(first,)+perm
                f=[]
                for i in range(k):
                    a,b=seq[i],seq[(i+1)%k]
                    if not adjU[a][b]: f.append(r_fn(a,b))
                if k+len(f)==8 and hall(f): return True
    return False
def vectors(F,cap,need):
    def rec(i,left,cur):
        if i==7:
            if left==0: yield tuple(cur)
            return
        for x in range(min(cap[i],left)+1):
            if (sum(cap[i+1:])>=left-x):
                yield from rec(i+1,left-x,cur+[x])
    yield from rec(0,need,[])
# graphs on 7 vertices via atlas (all 1044), G[U] = atlas graph; F = complement
atlas=[g for g in graph_atlas_g() if g.number_of_nodes()==7]
print(len(atlas))
open_vecs=[]
tot=0
for g in atlas:
    adjU=[[g.has_edge(a,b) for b in range(7)] for a in range(7)]
    Fp=[(a,b) for a,b in pairs if not adjU[a][b]]
    cap=[10-g.degree(x) for x in range(7)]
    need=29+len(Fp)
    if sum(cap)<need: continue
    # vectors up to symmetry: skip symmetry (small)
    seen=set()
    for n in vectors(Fp,cap,need):
        tot+=1
        r_fn=lambda a,b: max(0,min(n[a],n[b])-2)
        if not closes(adjU,n,Fp,r_fn):
            open_vecs.append((sorted(d for _,d in g.degree()),Fp,n,g))
print('total vectors',tot,'open',len(open_vecs))
import collections
cls=collections.defaultdict(list)
for deg,Fp,n,g in open_vecs:
    key=nx.weisfeiler_lehman_graph_hash(g)
    cls[(key,tuple(deg))].append(n)
for k,v in cls.items(): print(k[1],len(v),sorted(set(tuple(sorted(x)) for x in v)))
