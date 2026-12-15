from itertools import permutations
def edges(p,S):
 k=len(p)
 def deleted(Q):
  Q=sorted(Q)
  if len(Q)%2 or any(Q[i]+1!=Q[i+1] for i in range(0,len(Q),2)):return None
  return set(Q[::2])
 d=deleted(S); e=deleted(p[i] for i in S)
 if d is None or e is None:return None
 return [(i,i+1) for i in range(k-1) if i not in d]+[(k+i,k+i+1) for i in range(k-1) if i not in e]+[(i,k+p[i]) for i in S]
def paths(n,E,T):
 D=[[] for _ in range(n)]
 for u,v in E:D[u].append(v);D[v].append(u)
 assert all(len(D[i])==(1 if i in T else 2) for i in range(n))
 R=set(range(n)); P=[]
 while R:
  q=[R.pop()]
  for u in q:
   for v in D[u]:
    if v in R:R.remove(v);q.append(v)
  P.append(frozenset(T.intersection(q)))
 return P
for k in range(2,6):
 x=y=z=0
 for p in permutations(range(k)):
  parity=not k%2 and all((i-j)%2 for i,j in enumerate(p))
  descent=any(p[i]-p[i+1]==1 for i in range(k-1))
  if not (parity or descent):continue
  x+=parity;y+=descent
  O={0,k}; I={k-1,2*k-1}; T=O|I
  m=2*k+1
  for S in ({i for i in range(k) if b>>i&1} for b in range(1,1<<k)):
   E=edges(p,S)
   if E is None:continue
   P=paths(2*k,E,T)
   if any(len(t)!=2 or not(t&O) or not(t&I) for t in P):continue
   for twists in range(1<<k):
    def lab(u,s):
     a,i=divmod(u,k)
     return a*m+(2*k-i if s else i)
    H=[]
    for u,v in E:
     twist=((twists>>u)&1) if u<k<=v else 0
     for s in range(2): H.append((lab(u,s),lab(v,s^twist)))
    for c in (k,m+k): H.extend(((c-1,c),(c,c+1)))
    Q=paths(2*m,H,{0,2*k,m,m+2*k})
    assert set(Q)=={frozenset({0,2*k}),frozenset({m,m+2*k})}
    z+=1
   break
  else:raise AssertionError((k,p))
 print(k,x,y,z)
