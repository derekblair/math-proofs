from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
def match(S):
 if not S:yield ();return
 a,*T=S
 for b in T:
  for M in match(tuple(x for x in T if x!=b)):yield ((a,b),)+M
def connected(A,B):
 S={0}
 while 1:
  T=S|{y for x,y in A+B if x in S}|{x for x,y in A+B if y in S}
  if T==S:return len(S)==2*len(A)
  S=T
@lru_cache(None)
def compatible(A):return [B for B in match(tuple(range(2*len(A)))) if connected(A,B)]
def protected(n,E,D):
 by=defaultdict(Counter)
 for k in range(1,min(4,(4*n-2*len(E))//2)+1):
  for F in combinations(E,n-k):
   d=[0]*n;p=list(range(n))
   def r(x):
    while p[x]!=x:x=p[x]
    return x
   for x,y in F:
    d[x]+=1;d[y]+=1
    a,b=r(x),r(y)
    if d[x]>2 or d[y]>2 or a==b:break
    p[a]=b
   else:
    if any(2-d[x]>4-D[x] for x in range(n)):continue
    G=defaultdict(list);i=0
    for x in range(n):
     for l in range(2-d[x]):G[r(x)].append(i);i+=1
    A=tuple(sorted(tuple(q) for q in G.values()))
    for B in compatible(A):by[tuple(d)][B]+=1
 return sorted((k,len(cs),min(cs),max(cs)) for k in range(1,5) if (cs:=[c for d,C in by.items() if (2*n-sum(d))==2*k for c in C.values()]))
for kind,E,opts in [('sun',((0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)),list(product([False,True],repeat=3))),('bip',tuple((i,j) for i in range(3) for j in range(3,6)),list(product([False,True],repeat=2)))]:
 for mask in opts:
  add=tuple(e for i,e in enumerate(((0,1),(0,2),(1,2)) if kind=='sun' else ((0,1),(3,4))) if mask[i])
  ep=E+add;D=[sum(i in e for e in ep) for i in range(6)]
  expected=(
   {0:[(1,3,2,2),(2,6,3,3)],1:[(1,3,2,5),(2,2,3,3)],2:[(1,1,8,8)],3:[]}
   if kind=='sun' else
   {0:[(1,9,4,4),(2,27,3,4),(3,15,2,4)],1:[(1,6,4,4),(2,3,4,4)],2:[(1,1,8,8)]}
  )
  actual=protected(6,ep,D)
  assert all(minimum>=2 for _,_,minimum,_ in actual)
  assert actual==expected[sum(mask)]
  print(kind,mask,D,actual)

  if kind=='sun' and all(mask):
   C1=[0,3,1,5,2,4]
   C2=[0,1,5,3,4,2]
   cyc=lambda V:{tuple(sorted(e)) for e in zip(V,V[1:]+V[:1])}
   assert all(len(C)==6 and C<=set(ep) for C in (cyc(C1),cyc(C2)))
   assert cyc(C1)!=cyc(C2)
