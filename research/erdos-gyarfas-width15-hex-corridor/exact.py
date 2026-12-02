from itertools import product,combinations
F=("012abc","10pqrw","21wstu","0cdefp","2ughia")
optional=((1,4),(2,3),(3,4))
def edges(A):return list(zip(A,A[1:]+A[:1]))
X=[[(None,None)]+list(product(edges(F[i]),edges(F[j]))) for i,j in optional]
def graph(fs):
 g={a:set() for f in fs for a in f}
 for f in fs:
  for a,b in edges(f):
   g[a].add(b);g[b].add(a)
 return g
def dyads(g):
 paths=[]
 def dfs(a,v,A):
  for w in g[v]:
   if w==a and len(A) in [4,8,16,32]:
    paths.append(A)
    return True
   if w>a and w not in A:
    if dfs(a,w,A+w):return True
  return False
 for a in g:
  if dfs(a,a,a):return paths
 return paths
from collections import Counter
N=Counter();V=[]
for c in product(*X):
 d={}
 def r(x):
  while x in d:x=d[x]
  return x
 for a,b in c:
  if a is None:continue
  for x,y in zip(a,b[::-1]):
   x,y=r(x),r(y)
   if x!=y:d[max(x,y)]=min(x,y)
 U=tuple(''.join(map(r,f)) for f in F)
 if any(len(set(f))!=6 for f in U):continue
 outs=[set(out) for out in U]
 ES=[{frozenset(e) for e in edges(f)} for f in U]
 valid=True
 for i,j in combinations(range(5),2):
  T=outs[i]&outs[j]
  if T and (len(T)!=2 or frozenset(T) not in ES[i]&ES[j]):valid=False;break
  if (i,j) in optional and bool(T)!=(c[optional.index((i,j))][0] is not None):
   valid=False;break
 if not valid:continue
 g=graph(U)
 if max(map(len,g.values()))>3:continue
 N['valid']+=1
 if not dyads(g):V.append((U,c))
assert N=={'valid':17} and len(V)==2
print(N,'survive',len(V))
expected=[
 {(a,b):p for a,b,p in [('c','a','cdia'),('c','u','cdeu'),('p','a','pfedia'),('p','u','pfeu')]},
 {(a,b):p for a,b,p in [('c','a','cdea'),('c','u','cdefgu'),('p','a','pfea'),('p','u','pfgu')]},
]
for (U,c),R in zip(V,expected):
 print(U,c)
 g=graph(U[3:])
 for (a,b),p in sorted(R.items()):
  assert p[0]==a and p[-1]==b
  assert len(p) in [4,6] and len(p)==len(set(p))
  assert not set(p)&set('012')
  assert all(y in g[x] for x,y in zip(p,p[1:]))
  print('predecessor',a,'successor',b,'outside path',p,'length',len(p)-1)
for l,E in [(2,set()),(3,{3}),(4,{1,2}),(5,{1,2,5}),(6,{1,3,4,6}),(7,{2,3,4,5,7})]:
 assert {d for d in range(1,l+1) if d+l not in {4,8,16,32} and 15+l-d not in {4,8,16,32}}==E
print('short exterior chord palette reproduced for path lengths 2..7')

