from itertools import combinations
def abstract(L):
 good=[]
 for r in range(L+1):
  if r%2!=L%2:continue
  for term in combinations(range(L),r):
   gap=[((term[(i+1)%r]-term[i]-1)%L) for i in range(r)]
   if any(x<2 or x%2 for x in gap):continue
   good.append((r,tuple(sorted(gap))))
 return set(good)
assert abstract(3)=={(1,(2,))}
assert abstract(4)=={(0,())}
assert abstract(5)=={(1,(4,))}
assert abstract(8)=={(0,()),(2,(2,4))}
for L in (3,4,5,8):print('synthetic-gap control',L,sorted(abstract(L)))
def ad(V,E):
 G={v:set() for v in V}
 for a,b in E:
  assert a!=b and b not in G[a]
  G[a].add(b);G[b].add(a)
 return G
def cycles(g):
 Z=[]
 def dfs(L):
  if len(L)>=3 and L[0] in g[L[-1]] and L[1]<L[-1]:Z.append(L)
  for x in sorted(g[L[-1]]):
   if x>L[0] and x not in L:dfs(L+(x,))
 for x in sorted(g):dfs((x,))
 return Z
def match(P):
 if not P:yield ();return
 a=P[0]
 for k,b in enumerate(P[1:],1):
  for M in match(P[1:k]+P[k+1:]):yield ((a,b),)+M
P=[[0,1],[0,2],[0,3],[1,4],[2,4],[3,4],[1,2,3]]
E= [(a,5+b) for b,L in enumerate(P) for a in L]
s=12;Q=tuple(range(5,11))
G=ad(range(13),E+[(s,b) for b in Q]);assert len(G[s])==6 and all(len(B)==3 for x,B in G.items() if x!=s)
assert all((u in range(5,12)) != (v in range(5,12)) for u in G for v in G[u])
n=C=Z=0
for M in match(Q):
 J=ad(range(12),E+list(M));N={frozenset(e) for e in M};assert all(len(L)==3 for L in J.values())
 n+=1
 for L in cycles(J):
  C+=1
  q=len(L);I=[j for j in range(q) if frozenset((L[j],L[(j+1)%q])) in N]
  R=[]
  if not I:R=[L]
  else:
   for a,b in zip(I,I[1:]+[I[0]+q]):
    H=tuple(L[i%q] for i in range(a+1,b+1))
    assert len(H)-1>=2 and (len(H)-1)%2==0
    R.append(H+(s,))
   assert len(I)%2==q%2 and q>=3*len(I)
  for U in R:
   assert len(set(U))==len(U) and all(b in G[a] for a,b in zip(U,U[1:]+U[:1]))
   Z+=1
 assert J
assert n==15
print('actual marked hub control',n,'matchings',C,'suppression cycles',Z,'verified original cycles')
