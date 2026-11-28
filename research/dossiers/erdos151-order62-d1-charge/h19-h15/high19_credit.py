"""Old-root baseline and mixed-safe upgraded quarter rewards."""
from itertools import permutations
from functools import cache
import support
def baseline(S,D,u,k,m):
    d=S[u].bit_count();a=sum(bool(S[u]>>v&1) for v in set(D))
    if (k,d) in support.BASE or a==0 and (k,d) in support.FULL:return 4
    if a==0 and (k,d)==(5,3) and sum(x.bit_count() for x in m)==5:return 2
    if a<=1:return support.W.get((k,d),0)
    return 0

@cache
def low_options(d,m):
 E={frozenset(e) for e in support.links[4]}
 N=[{v for v in range(8) if frozenset((u,v)) in E} for u in range(8)]
 roots=[u for u in range(8) if len(N[u])==3]
 low={u:next(v for v in N[u] if len(N[v])==2) for u in roots}
 assert len(set(low.values()))==len(roots)==4 and all(sum(len(N[v])==2 for v in N[u])==1 for u in roots)
 out=set()
 for u in roots:
  T=set(range(8))-N[u]-{u}
  for q in permutations(N[u]):
   sig=tuple(sorted(sum(1<<i for i,v in enumerate(q) if x in N[v]) for x in T))
   if sig==m:out.add(q.index(low[u]))
 assert out
 return out

def pairs(S,active,u,k,m):
 a=baseline(S,active,u,k,m)
 if k!=4 or a==4 or S[u].bit_count()!=3:return a
 N=[v for v in range(9) if S[u]>>v&1]
 return 4 if all(N[i] not in active for i in low_options(3,tuple(m))) else a

def upgraded(S,active,u,k,m):
    a=pairs(S,active,u,k,m)
    if (k,S[u].bit_count())==(5,2) and not any(S[u]>>v&1 for v in active):
        return 2
    return a
