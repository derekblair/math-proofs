from itertools import product
from collections import deque
D=(1,2,3); F=range(4)
def add(T,a):
 Q=[]
 for x,y in product(D,repeat=2):
  S={z^(c^y if a else 0) for c in D if c!=y for z in F if T[(x-1)*3+c-1]>>z&1}
  Q.append(sum(1<<x for x in S))
 return tuple(Q)
id0=(1,0,0,0,1,0,0,0,1)
todo=[(id0,0)]; out={(id0,0):''}
for T,n in todo:
 for a in (0,1):
  S=(add(T,a),min(n+a,2))
  if S not in out:out[S]=out[(T,n)]+str(a);todo.append(S)
print('total',len(out))
for (T,k),w in out.items():
 print(w or '-',k,T[0],T[1],sum(bool(p&1) for p in T))
 assert (any(x&1 for x in T))==(k!=1)
