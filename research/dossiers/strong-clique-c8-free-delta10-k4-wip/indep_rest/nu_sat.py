import sys, itertools
from pysat.solvers import Cadical153
m=int(sys.argv[1]); n=2*m
var={}
c=0
for i in range(n):
    for j in range(i+1,n):
        c+=1; var[(i,j)]=c
def v(i,j): return var[(min(i,j),max(i,j))]
s=Cadical153()
for i in range(m): s.add_clause([v(2*i,2*i+1)])
for i in range(m):
    for j in range(i+1,m):
        s.add_clause([v(a,b) for a in (2*i,2*i+1) for b in (2*j,2*j+1)])
def find_c8(adj):
    # return list of 8-cycles' vertex sequences (one or several)
    res=[]
    for st in range(n):
        path=[st]; 
        def dfs(u):
            if len(path)==8:
                if st in adj[u]: res.append(path[:]); 
                return len(res)>=200
            for w in adj[u]:
                if w>st and w not in path:
                    path.append(w)
                    if dfs(w): return True
                    path.pop()
            return False
        if dfs(st): break
    return res
it=0
while True:
    if not s.solve(): print("UNSAT m=%d iters=%d"%(m,it)); break
    mod=set(x for x in s.get_model() if x>0)
    adj=[set() for _ in range(n)]
    for (i,j),x in var.items():
        if x in mod: adj[i].add(j); adj[j].add(i)
    cs=find_c8(adj)
    if not cs:
        print("SAT m=%d: C8-free model edges=%d"%(m,sum(len(a) for a in adj)//2)); break
    for cyc in cs:
        s.add_clause([-v(cyc[k],cyc[(k+1)%8]) for k in range(8)])
    it+=1
