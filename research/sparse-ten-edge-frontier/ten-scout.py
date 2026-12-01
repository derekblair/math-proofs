from ast import literal_eval
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re,sys
limit=10
def normalized(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E: adj[u].add(v);adj[v].add(u)
    groups=defaultdict(list)
    for i,z in enumerate(adj):groups[len(z)].append(i)
    e=set(E)
    best=None
    for pp in product(*[permutations(v) for k,v in sorted(groups.items())]):
        p=[i for P in pp for i in P]
        a=tuple((i,j) for i,j in combinations(range(n),2) if tuple(sorted((p[i],p[j]))) in e)
        if best is None or a<best:best=a
    return best
def kernel(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    hubs=[u for u in range(n) if len(adj[u])>2]
    if not hubs:return ('cycle',n)
    seen=set(); seg=[]
    for u in hubs:
        for v in adj[u]:
            if frozenset((u,v)) in seen:continue
            p,q,l=u,v,1
            seen.add(frozenset((p,q)))
            while q not in hubs:
                p,q=q,next(iter(adj[q]-{p}));l+=1
                seen.add(frozenset((p,q)))
            assert u!=q
            seg.append((u,q,l))
    assert len(seen)==len(E) and sum(l for _,_,l in seg)==len(E)
    def encode(p):
        d=dict(zip(p,range(len(p))))
        z=Counter((min(d[u],d[v]),max(d[u],d[v]),l) for u,v,l in seg)
        return tuple(sorted(k+(m,) for k,m in z.items()))
    return len(hubs),min(map(encode,permutations(hubs)))
levels=defaultdict(dict)
for k in range(3,limit+1):
    E=tuple(sorted((min(i,(i+1)%k),max(i,(i+1)%k)) for i in range(k)))
    levels[k][('cycle',k)]=(k,E)
for k in range(3,limit+1):
    for q,(n,E) in levels[k].items():
        for u,v in combinations(range(n),2):
            for l in range(1,limit-k+1):
                if l==1 and (u,v) in E:continue
                ar=(u,)+tuple(range(n,n+l-1))+(v,)
                F=tuple(sorted(set(E)|{tuple(sorted(x)) for x in zip(ar,ar[1:])}))
                h=n+l-1
                c=kernel(h,F)
                if c not in levels[k+l]:levels[k+l][c]=(h,F)

known={}
for x in Path('P11-INV.log').read_text().splitlines():
 p=re.match(r'^([^ ]+) (\(.*\)) \d+ \(',x)
 if p:
  try:known[literal_eval(p[2])]=p[1]
  except (ValueError,SyntaxError):pass
assert len(known)==132
for k,lev in sorted(levels.items()):
 print('edges',k,'all',len(lev),'P11-absent-or-clique',sum(t not in known or known[t]=='K5' for t in lev))
 if k!=10:continue
 for code,(n,E) in sorted(lev.items(),key=lambda x:(x[1][0],str(x[0]))):
  if code in known and known[code]!='K5':continue
  deg=sorted(sum(v in e for e in E) for v in range(n))
  print(code,'n',n,'degree',deg,'edges',normalized(n,E))
