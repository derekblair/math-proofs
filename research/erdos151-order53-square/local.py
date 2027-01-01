from itertools import combinations,permutations
W=tuple(sum(1<<j for j in range(8) if (i-j)%8 in (1,4,7)) for i in range(8))
def bits(b):return [i for i in range(8)if b>>i&1]
def mask(v):return sum(1<<i for i in v)
def adj(W,i,j):return bool(W[i]>>j&1)
def rel(W,B,C,i):
 a=W[i]&B;b=W[i]&C
 return a.bit_count()==b.bit_count()==1 or (a.bit_count()!=b.bit_count() and not(a&b))
def graph(free,n,deg,A):
 if n==8:
  if not any(deg):yield tuple(A)
  return
 choose=[i for i in range(n+1,8)if deg[i]>0]
 for x in combinations(choose,deg[n]):
  if any(adj(A,i,j)for i,j in combinations(x,2)):continue
  if any(A[i]&A[n] for i in x):continue
  B=A.copy();d=deg.copy()
  d[n]=0
  for i in x:
   d[i]-=1; B[n]|=1<<i; B[i]|=1<<n
  if all(d[i]<=sum(d[j]>0 for j in range(n+1,8)if i!=j) for i in range(n+1,8)):
   yield from graph(free,n+1,d,B)
G=[g for g in graph(range(8),0,[3]*8,[0]*8)
   if not any(all(not adj(g,i,j)for i,j in combinations(s,2))for s in combinations(range(8),4))]
WG={tuple(mask(j for j,y in enumerate(p)if adj(W,a,y))for a in p)for p in permutations(range(8))}
assert set(G)==WG
print('cubic triangle-free with alpha<=3: all',len(G),'labeled graphs Wagner')
sq=[q for q in combinations(range(8),4) if all((W[i]&mask(q)).bit_count()==2 for i in q)]
assert len(sq)==4
for q in sq:
 u=mask(q);v=255^u
 assert all((W[i]&v).bit_count()==1 for i in q)
 assert all((W[i]&u).bit_count()==1 for i in bits(v))
 p={i:bits(W[i]&v)[0]for i in q}
 assert all(adj(W,p[i],p[j])for i,j in combinations(q,2)if not adj(W,i,j))
 # the rotation of the canonical chosen square under W translations hits every square
 assert set(q) in [{(x+i)%8 for x in (0,1,4,5)} for i in range(8)]
for i in range(8):
 others=bits(255^(W[i]|1<<i));cs={x:W[i]&W[x]for x in others}
 assert sorted(v.bit_count()for v in cs.values())==[1,1,2,2]
 assert len(set(cs.values()))==4
 for x,y in combinations(others,2):
  assert adj(W,x,y)==(cs[x].bit_count()==cs[y].bit_count()==1 or (cs[x].bit_count()!=cs[y].bit_count() and not(cs[x]&cs[y])))
print('local square and relative-neighbor properties verified')
