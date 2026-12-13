# Does every minimal bad-candidate (F,n) of W70 / W5 admit a staircase-valid S (Delta=11) with 2|F[S]| > (7-m)(m-1)?
import itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
def valid(S,n):
    ns=sorted((n[x] for x in S),reverse=True); m=len(ns)
    return all(ns[a]>=min(6,4+2*(m-1-a)) for a in range(m))
def route(F,n,N):
    for m in range(N,2,-1):
        for S in itertools.combinations(range(N),m):
            if not valid(S,n): continue
            fs=sum(1 for a,b in F if a in S and b in S)
            if 2*fs>(7-m)*(m-1): return S
    return None
def check(N,capf,needf,label):
    gs=[g for g in graph_atlas_g() if g.number_of_nodes()==N and g.number_of_edges()>=1]
    fails=[]; tot=0
    for g in gs:
        F=[(min(a,b),max(a,b)) for a,b in g.edges()]; d=[g.degree(x) for x in range(N)]
        cap=[capf(d[x]) for x in range(N)]; need=needf(len(F))
        if sum(cap)<need: continue
        def rec(i,rem,cur):
            nonlocal tot
            if i==N:
                if rem==0:
                    tot+=1
                    if route(F,cur,N) is None: fails.append((F,tuple(cur)))
                return
            lo=max(0,rem-sum(cap[i+1:])); hi=min(cap[i],rem)
            for v in range(lo,hi+1): rec(i+1,rem-v,cur+[v])
        rec(0,need,[])
    print(label,'checked',tot,'fails',len(fails))
    return fails
f70=check(7,lambda d:min(11,5+d),lambda f:36+f,'W70')
import collections
print(collections.Counter(len(F) for F,n in f70))
f5=check(5,lambda d:min(11,7+d),lambda f:40+f,'W5 eout=7')
print(f5[:5])
