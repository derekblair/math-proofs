import itertools, sys
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n=int(sys.argv[1]); target=int(sys.argv[2])
P=list(itertools.combinations(range(n),2)); var={e:i+1 for i,e in enumerate(P)}
def v(a,b): return var[(min(a,b),max(a,b))]
cl=[]
for S in itertools.combinations(range(n),8):
    s0=S[0]
    for perm in itertools.permutations(S[1:]):
        if perm[0]>perm[-1]: continue
        cyc=(s0,)+perm
        cl.append([-v(cyc[i],cyc[(i+1)%8]) for i in range(8)])
card=CardEnc.atleast([var[e] for e in P],bound=target,top_id=len(P),encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses)
# symmetry: vertex 0 max degree? skip
r=s.solve(); print(n,target,r)
if r:
    m=s.get_model(); E=[e for e in P if m[var[e]-1]>0]; print(len(E),E)
