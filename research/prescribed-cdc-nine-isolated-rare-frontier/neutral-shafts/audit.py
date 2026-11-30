from itertools import product
from stencils import transfer, Q, O, quartets
from explore import out
D=(1,2,3)
def prepend(T,k):
    V=[]
    for a,b in product(D,repeat=2):
        L=set()
        for x in D:
            if x==a:continue
            p=(a^x) if k else 0
            L.update(z^p for z in range(4) if T[3*(x-1)+b-1]&(1<<z))
        V.append(sum(1<<v for v in L))
    return tuple(V)
def cuts_prepend(X,k):
    return tuple(min([4]+[(a!=x)+(x!=k)+X[2*x+b] for x in (0,1)]) for a,b in product((0,1),repeat=2))
E=(1,0,0,0,1,0,0,0,1)
Z=(0,1,1,0)
X={(E,0):''}
queue=list(X)
for T,n in queue:
 for k in (0,1):
  q=prepend(T,k),min(n+k,2)
  if q not in X:
   X[q]=str(k)+X[(T,n)]
   queue.append(q)
assert set(X)==set(out)
for (T,n),s in X.items():
 assert T==tuple(sum(1<<x for x in e) for e in transfer(s))
 assert n==min(2,s.count('1'))
 assert (any(x&1 for x in T))==(n!=1)
 if n==1 and len(s)>1:assert any(x.bit_count()>=2 for x in T)
assert sum(1 for k in X if k[1]==1)==7
Y={(E,Z):''}
q=list(Y)
for T,C in q:
 for k in (0,1):
  u=prepend(T,k),cuts_prepend(C,k)
  if u not in Y:Y[u]=str(k)+Y[T,C];q.append(u)
assert len(Y)==42
for (T,C),w in Y.items():
 assert tuple(sum(1<<x for x in e) for e in transfer(w))==T
 for a,b in product((0,1),repeat=2):
  best=4
  for P in product((0,1),repeat=len(w)):
   pai=(a,*P,b)
   cost=sum(x!=y for x,y in zip(pai,pai[1:]))+sum(a!=int(b) for a,b in zip(P,w))
   best=min(best,cost)
  assert C[2*a+b]==best
 if C[0]==4:assert 15 in T
print('Certified 22 load/count states and 42 load/cut states')
for G in [Q[0],*O]:print(quartets(Q[0],G,Q[0]))
