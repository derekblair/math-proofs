# Native, Neon review pending. Is there a C8-free graph on N vertices with >= E edges, max degree <= D,
# in which every 7-vertex set spans <= M edges?  (lazy C8 clauses; UNSAT => every such graph has a 7-set with >= M+1 edges)
import itertools, sys, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153
N,E,M,D=map(int,sys.argv[1:5])
pool=IDPool(); P=list(itertools.combinations(range(N),2))
x={e:pool.id(e) for e in P}
def v(a,b): return x[(min(a,b),max(a,b))]
cl=[]
cl+=CardEnc.atleast([x[e] for e in P],bound=E,vpool=pool,encoding=EncType.totalizer).clauses
for a in range(N):
    cl+=CardEnc.atmost([v(a,b) for b in range(N) if b!=a],bound=D,vpool=pool,encoding=EncType.seqcounter).clauses
if M<21:
    for S in itertools.combinations(range(N),7):
        cl+=CardEnc.atmost([v(a,b) for a,b in itertools.combinations(S,2)],bound=M,vpool=pool,encoding=EncType.seqcounter).clauses
# symmetry breaking: degree of vertex i >= degree of vertex i+1 (non-increasing)  -- via simple lex on adjacency rows is complex; use deg order with totalizer-free trick skipped
s=Cadical153(bootstrap_with=cl)
def cycles8(adj,limit=2000):
    out=[]
    def dfs(p,seen):
        if len(out)>=limit: return
        u=p[-1]
        if len(p)==8:
            if p[0] in adj[u] and p[1]<p[-1]: out.append(list(p))
            return
        for w in adj[u]:
            if w not in seen and w>p[0]:
                seen.add(w); p.append(w); dfs(p,seen); p.pop(); seen.discard(w)
    for s0 in range(N): dfs([s0],{s0})
    return out
it=0; t0=time.time()
while True:
    it+=1
    if not s.solve(): print('UNSAT',N,E,M,D,'it',it,round(time.time()-t0,1)); break
    ms=set(l for l in s.get_model() if l>0)
    adj={a:set() for a in range(N)}
    for (a,b) in P:
        if x[(a,b)] in ms: adj[a].add(b); adj[b].add(a)
    cyc=cycles8(adj)
    if not cyc:
        Ed=[e for e in P if x[e] in ms]; print('SAT',N,E,M,D,len(Ed),Ed); break
    for c in cyc: s.add_clause([-v(c[i],c[(i+1)%8]) for i in range(8)])
    if it%200==0: print('it',it,round(time.time()-t0,1),flush=True)
