from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path

def bits(m):
 while m:
  q=m&-m;yield q.bit_length()-1;m^=q
def add(g,x,y):
 h=list(g);h[x]|=1<<y;h[y]|=1<<x;return tuple(h)
def path(g,x,y,n):
 def f(u,T,d):
  if d==1:return bool(g[u]>>y&1)
  return any(f(v,T^(1<<v),d-1) for v in bits(g[u]&T))
 return f(x,((1<<len(g))-1)&~((1<<x)|(1<<y)),n)
@lru_cache(None)
def orders(m):
 return [tuple(j for i in p for j in (2*i+(s>>i&1),2*i+1-(s>>i&1))) for p in permutations(range(m)) for s in range(1<<m)]
def key(g,m):
 return min(sum((g[a]>>b&1)<<(i*(2*m)+j) for i,a in enumerate(p) for j,b in enumerate(p) if i<j) for p in orders(m))
def extend(g,m,i=0):
 if i==m-1:
  yield g;return
 for x,y in product((2*i,2*i+1),(2*m-2,2*m-1)):
  if not path(g,x,y,5):yield from extend(add(g,x,y),m,i+1)
bank={1:[(2,1)]}
for m in range(2,7):
 seen={};cnt=0
 for g in bank[m-1]:
  for h in extend(add(g+(0,0),2*m-2,2*m-1),m):
   cnt+=1;seen[key(h,m)]=h
 bank[m]=list(seen.values())
 print(m,cnt,len(seen),bank[m],flush=True)

def completes(g):
 n=len(g);E=[(i,j) for i,j in combinations(range(n),2) if not(g[i]>>j&1) and not path(g,i,j,5)]
 def go(h,k):
  yield h
  for t,(i,j) in enumerate(E[k:],k):
   if not path(h,i,j,5):yield from go(add(h,i,j),t+1)
 return go(g,0)
def hits(x,n):return all(x&(3<<q) for q in range(0,n,2))
def record(g):
 n=len(g);d=[x.bit_count() for x in g]
 cs=[(1<<a)|(1<<b) for a,b in combinations(range(n),2) if path(g,a,b,4)]
 Z=sum(bool(g[a]>>b&1 and hits(g[a]|g[b]|(1<<a)|(1<<b),n)) for a,b in combinations(range(n),2))
 masks=[]
 for A in range(1,1<<n):
  if any(A&u==u for u in cs):continue
  P=sum(1<<i for i in bits(A) if hits(A|g[i]|(1<<i),n))
  if P:masks.append((A,P,max([A.bit_count()]+[d[i]+1 for i in bits(A)])))
 return d,Z,masks
def wit(d,Z,M,delta):
 n=len(d);room=[delta-x for x in d]
 for w in range(1<<n):
  wc=w.bit_count()
  if wc>5:continue
  for b in [0]+[1<<i for i in bits(w) if wc<5]:
   if Z+sum(room[i] for i in bits(w))+sum(room[i] for i in bits(b))>5*delta-10:continue
   if all((A&w).bit_count()+(A&b).bit_count()>=P.bit_count() for A,P in M):return w,b
left=[]
for k,hi in [(3,7),(4,19)]:
 A={key(g,k):g for u in bank[k] for g in completes(u)}
 print('support',k,len(A),flush=True);C=Counter()
 for i,g in enumerate(A.values()):
  d,z,Ms=record(g)
  for delta in range(max(5,max(d)),hi+1):
   M=[(a,p) for a,p,v in Ms if v<=delta];U=0
   for a,p in M:U|=p
   room=[delta-d[j] if U>>j&1 else 0 for j in range(2*k)]
   C['all']+=1
   opp=z+sum(max(room[j],room[j+1],2*any(p&(3<<j)==(3<<j) for a,p in M)) for j in range(0,2*k,2))
   if opp<=5*delta-10:C['paired']+=1
   elif wit(d,z,M,delta):C['dual']+=1
   else:
    C['left']+=1;left.append((k,i,delta,g,z,M))
 print(k,dict(C),flush=True)
print('residual compact',[(k,i,d,z,len(M)) for k,i,d,g,z,M in left],flush=True)

