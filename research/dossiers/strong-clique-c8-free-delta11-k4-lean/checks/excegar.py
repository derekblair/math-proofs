import itertools, sys, networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n=int(sys.argv[1]); target=int(sys.argv[2]); extra=sys.argv[3] if len(sys.argv)>3 else ""
P=list(itertools.combinations(range(n),2)); var={e:i+1 for i,e in enumerate(P)}
def v(a,b): return var[(min(a,b),max(a,b))]
card=CardEnc.atleast([var[e] for e in P],bound=target,top_id=len(P),encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=card.clauses)
# symmetry breaking: degree of vertex 0 >= degree of others (weak): skip
def find8(E):
    adj={i:set() for i in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    out=[]
    def dfs(path,seen):
        if len(out)>=200: return
        u=path[-1]
        if len(path)==8:
            if path[0] in adj[u]: out.append(list(path))
            return
        for w in adj[u]:
            if w not in seen and w>path[0]:
                seen.add(w); path.append(w); dfs(path,seen); path.pop(); seen.discard(w)
    for s0 in range(n):
        dfs([s0],{s0})
        if out: break
    return out
it=0
while True:
    it+=1
    if not s.solve(): print(n,target,"UNSAT after",it); break
    m=s.get_model(); E=[e for e in P if m[var[e]-1]>0]
    cs=find8(E)
    if not cs: print(n,target,"SAT",len(E),E); break
    for c in cs: s.add_clause([-v(c[i],c[(i+1)%8]) for i in range(8)])
    if it%200==0: print("it",it,flush=True)
