import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
D=int(sys.argv[1]); M=eval(sys.argv[2]); m=int(sys.argv[3]); target=int(sys.argv[4]); tl=float(sys.argv[5]) if len(sys.argv)>5 else 600
n=7+m; K=range(7)
pairs=list(itertools.combinations(range(n),2))
gv={};cv={};c=0
for p in pairs: c+=1; gv[p]=c
for p in pairs: c+=1; cv[p]=c
top=c; cl=[]
Mset={tuple(sorted(e)) for e in M}
for p in pairs:
    cl.append([-cv[p],gv[p]])
    if p[1]<7: cl.append([gv[p]] if p not in Mset else [-gv[p]])
# strong clique
for p,q in itertools.combinations(pairs,2):
    if set(p)&set(q): continue
    cl.append([-cv[p],-cv[q]]+[gv[tuple(sorted((a,b)))] for a in p for b in q])
# tau>=3 for C[K]
for a,b in itertools.combinations(K,2):
    cl.append([cv[p] for p in pairs if p[1]<7 and a not in p and b not in p])
def addcard(lits,bound,kind):
    global top
    enc=(CardEnc.atmost if kind=='le' else CardEnc.atleast)(lits=lits,bound=bound,top_id=top,encoding=EncType.seqcounter)
    top=max(top,enc.nv); cl.extend(enc.clauses)
for v in range(n): addcard([gv[tuple(sorted((v,w)))] for w in range(n) if w!=v],D,'le')
addcard([cv[p] for p in pairs],target,'atleast')
S=Cadical153(bootstrap_with=cl)
def find_c8(adj,limit=300):
    out=set()
    def dfs(path,vis):
        if len(out)>=limit: return
        if len(path)==8:
            if path[0] in adj[path[-1]]:
                cyc=path; out.add(frozenset(gv[tuple(sorted((cyc[i],cyc[(i+1)%8])))] for i in range(8)))
            return
        for w in adj[path[-1]]:
            if w>path[0] and w not in vis:
                path.append(w);vis.add(w);dfs(path,vis);path.pop();vis.discard(w)
    for s in range(n): dfs([s],{s})
    return out
t=time.time();it=0;added=0
while time.time()-t<tl:
    it+=1
    if not S.solve(): print('UNSAT D=%d M=%s m=%d target=%d iters=%d clauses=%d time=%.0f'%(D,M,m,target,it,added,time.time()-t)); sys.exit()
    mod=set(l for l in S.get_model() if l>0)
    adj=[set() for _ in range(n)]
    for p in pairs:
        if gv[p] in mod: adj[p[0]].add(p[1]);adj[p[1]].add(p[0])
    cs=find_c8(adj)
    if not cs:
        Cn=sum(1 for p in pairs if cv[p] in mod)
        print('SAT D=%d M=%s m=%d target=%d |C|=%d iters=%d'%(D,M,m,target,Cn,it)); sys.exit()
    for cy in cs: S.add_clause([-v for v in cy]); added+=1
print('TIMEOUT iters',it,'clauses',added)
