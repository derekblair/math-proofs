# Graph-level CNF (native, Neon review pending): "every simple graph on n vertices with >= k edges contains a C8".
# Vars 1..C(n,2): edge {i,j} (i<j) in lexicographic order. C8 clauses: for each 8-cycle of K_n, (¬e1 ∨ … ∨ ¬e8).
# Cardinality: sum(edges) >= k via pysat sequential counter (aux vars after the edge vars).
import itertools, sys
from pysat.card import CardEnc, EncType
n,k=int(sys.argv[1]),int(sys.argv[2])
E={e:i+1 for i,e in enumerate(itertools.combinations(range(n),2))}
cl=[]
for S in itertools.combinations(range(n),8):
    for p in itertools.permutations(S[1:]):
        if p[0]<p[-1]:
            c=(S[0],)+p; cl.append([-E[tuple(sorted((c[i],c[(i+1)%8])))] for i in range(8)])
card=CardEnc.atleast(lits=list(E.values()),bound=k,top_id=len(E),encoding=EncType.seqcounter)
cl+=card.clauses; nv=max(len(E),card.nv)
with open(f'exc8_n{n}_k{k}.cnf','w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n'); [f.write(' '.join(map(str,c))+' 0\n') for c in cl]
print(n,k,'vars',nv,'clauses',len(cl))
