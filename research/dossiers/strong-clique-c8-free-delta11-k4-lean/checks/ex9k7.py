import itertools
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n=9; target=24
P=list(itertools.combinations(range(n),2)); var={e:i+1 for i,e in enumerate(P)}
def v(a,b): return var[(min(a,b),max(a,b))]
cl=[]
for S in itertools.combinations(range(n),8):
    for perm in itertools.permutations(S[1:]):
        if perm[0]>perm[-1]: continue
        c=(S[0],)+perm; cl.append([-v(c[i],c[(i+1)%8]) for i in range(8)])
for S in itertools.combinations(range(n),7):
    cl.append([-v(a,b) for a,b in itertools.combinations(S,2)])   # no K7
card=CardEnc.atleast([var[e] for e in P],bound=target,top_id=len(P),encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses); r=s.solve(); print("9 vertices, >=24 edges, C8-free, no K7:", r)
if r:
    m=s.get_model(); print([e for e in P if m[var[e]-1]>0])
