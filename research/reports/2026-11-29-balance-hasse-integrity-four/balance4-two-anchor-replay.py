"""Exact s=2,b≤2 cover integrity balancing; stdlib only."""
from itertools import product,combinations
from functools import lru_cache

# Direction code at a fixed endpoint: 1,3 anchor→0/1 and 2,4 0/1→anchor.
T=tuple((1,a,b) for a,b in product(range(3),repeat=2))+tuple((2,a,b) for a,b in product(range(5),repeat=2))
def build(C,cover):
 n=2;E=[(0,1)] if cover else []
 for t in C:
  m,a,b=T[t]
  if m==2:E.append((n,n+1))
  for i,f in enumerate((a,b)):
   if not f:continue
   j=n+(f-1)//2
   E.append((i,j) if f%2 else (j,i))
  n+=m
 return n,tuple(E)
def closure(n,E):
 A=[0]*n
 for i,j in E:A[i]|=1<<j
 for k in range(n):
  for i in range(n):
   if A[i]>>k&1:A[i]|=A[k]
 if any(A[i]>>i&1 for i in range(n)):return None
 if any(any(A[x]>>z&1 and A[z]>>y&1 for z in range(n)) for x,y in E):return None
 return A

def signature(t,order):
 m,f,g=T[t];lo=[0]*m;hi=[3]*m
 for i,d in enumerate((f,g)):
  if not d:continue
  j=(d-1)//2;r=order.index(i)+1
  if d%2:lo[j]=max(lo[j],r)
  else:hi[j]=min(hi[j],r)
 if m==2:hi[0]=min(hi);lo[1]=max(lo)
 if any(x>=y for x,y in zip(lo,hi)):return None
 return tuple(zip(lo,hi,(-1,1) if m==2 else (0,)))

def good(x,y,orders):
 s=[(signature(x,o),signature(y,o)) for o in orders]
 assert all(a is not None and b is not None for a,b in s)
 def same(a,b):return a[:2]==b[:2] and a[2]*b[2]>=0
 return any(all(same(a[i],b[j]) for a,b in s) for i in range(T[x][0]) for j in range(T[y][0]))

def bits(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1

def balance(n,A):
 V=(1<<n)-1;P=[sum(1<<i for i in range(n) if A[i]>>j&1) for j in range(n)]
 pairs=[(i,j) for i in range(n) for j in range(i+1,n) if not (A[i]>>j&1 or A[j]>>i&1)]
 if not pairs:return True
 pref={0:1};active=[0];arcs={}
 for _ in range(n):
  nxt={}
  for I in active:
   W=tuple(x for x in bits(V^I) if not P[x]&~I);arcs[I]=W
   for x in W:
    K=I|1<<x;nxt[K]=nxt.get(K,0)+pref[I]
  pref.update(nxt);active=list(nxt)
 suc={V:1}
 for I,W in reversed(arcs.items()):
  suc[I]=sum(suc[I|1<<x] for x in W)
 C=suc[0];assert C==pref[V]>0
 # Aggregate comparison counts along transitions adding i while j still absent.
 wins=[[0]*n for _ in range(n)]
 for I,W in arcs.items():
  for i in W:
   J=I|1<<i;q=pref[I]*suc[J]
   for j in bits(V^J):wins[i][j]+=q
 return any(C<=3*wins[i][j]<=2*C for i,j in pairs)

def verify(cover,orders):
 V=[i for i in range(len(T)) if closure(*build([i],cover)) is not None and all(signature(i,o) is not None for o in orders)]
 B={i:sum(1<<j for j in V if j>i and closure(*build((i,j),cover)) is not None and not good(i,j,orders)) for i in V}
 checked=valid=largest=0
 def scan(rest,C):
  nonlocal checked,valid,largest
  checked+=1
  n,E=build(C,cover);A=closure(n,E)
  if A is not None and (bool(A[0]&2),bool(A[1]&1))==((False,False) if len(orders)==2 else (True,False)):
   assert balance(n,A),(cover,orders,C,n,E)
   valid+=1;largest=max(largest,n)
  for i in bits(rest):scan(rest&B[i],C+(i,))
 scan(sum(1<<i for i in V),())
 return len(V),checked,valid,largest

for cover,orders in ((False,((0,1),(1,0))),(False,((0,1),)),(True,((0,1),))):
 print(cover,orders,verify(cover,orders),flush=True)
