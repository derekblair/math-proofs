import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); L=int(sys.argv[2]); K=8
idx={}; c=0
for a in range(n):
    for b in range(a+1,n): c+=1; idx[(a,b)]=c
def var(a,b): return idx[(min(a,b),max(a,b))]
cl=[]
for i in range(L): cl.append([var(i,(i+1)%L)])
top=c
for v in range(n):
    lits=[var(v,w) for w in range(n) if w!=v]
    enc=CardEnc.atleast(lits=lits,bound=4,top_id=top,encoding=EncType.seqcounter)
    top=max(top,enc.nv); cl+=enc.clauses
S=Cadical153(bootstrap_with=cl)
def find_c8(adj,limit=200):
    out=set()
    def dfs(path,vis):
        if len(out)>=limit: return
        if len(path)==K:
            if path[0] in adj[path[-1]]:
                cyc=tuple(path); 
                out.add(frozenset(var(cyc[i],cyc[(i+1)%K]) for i in range(K)))
            return
        for w in adj[path[-1]]:
            if w>path[0] and w not in vis:
                path.append(w);vis.add(w);dfs(path,vis);path.pop();vis.discard(w)
    for s in range(n): dfs([s],{s})
    return out
it=0;t=time.time();added=0
while True:
    it+=1
    if not S.solve():
        print('UNSAT n=%d L=%d iters=%d lazy_clauses=%d time=%.1f'%(n,L,it,added,time.time()-t)); break
    m=set(l for l in S.get_model() if 0<l<=c)
    adj=[set() for _ in range(n)]
    for (a,b),v in idx.items():
        if v in m: adj[a].add(b);adj[b].add(a)
    cs=find_c8(adj)
    if not cs:
        print('SAT: C8-free graph, mindeg',min(len(x) for x in adj),'edges',sorted((a,b) for (a,b),v in idx.items() if v in m)); break
    for cy in cs: S.add_clause([-v for v in cy]); added+=1
