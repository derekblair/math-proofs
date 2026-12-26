"""Exact chosen-matching / descending Kruskal and boundary forest replay."""
from itertools import combinations,permutations,product
from random import Random
from functools import lru_cache

def e(a,b):return (a,b) if a<b else (b,a)

def mk(n):
 p=list(range(n))
 def root(a):
  while p[a]!=a:
   p[a]=p[p[a]];a=p[a]
  return a
 def join(a,b):
  a,b=root(a),root(b)
  if a==b:return False
  p[a]=b;return True
 return join,root

def forest(n,E):
 # score=(pair rank, 0 flagged else 1); third coordinate unique stable ID.
 join,_=mk(n);out=[];discard=[]
 for a,b,key in sorted(E,key=lambda x:x[2],reverse=True):
  (out if join(a,b) else discard).append((a,b,key))
 return out,discard

def survives(n,E):
 return all(key[1] for _,_,key in forest(n,E)[1])

def compressed(n,E,B):
 T,D=forest(n,E)
 if any(not key[1] for _,_,key in D):return None
 G=[{} for _ in range(n)]
 for a,b,key in T:G[a][b]=key;G[b][a]=key
 todo=[v for v in range(n) if v not in B and len(G[v])==1]
 while todo:
  v=todo.pop()
  if len(G[v])!=1:continue
  u=next(iter(G[v]));del G[v][u];del G[u][v]
  if u not in B and len(G[u])==1:todo.append(u)
 for v in range(n):
  if v not in B and len(G[v])==2:
   (a,k),(b,l)=tuple(G[v].items())
   del G[v][a];del G[v][b];del G[a][v];del G[b][v]
   assert b not in G[a]
   G[a][b]=G[b][a]=min(k,l)
 return [(a,b,k) for a,Gv in enumerate(G) for b,k in Gv.items() if a<b]

def partitions(n,E,B,threshold):
 join,root=mk(n)
 for a,b,k in E:
  if k>=threshold:join(a,b)
 B=sorted(B)
 return tuple(root(u)==root(v) for i,u in enumerate(B) for v in B[:i])

def matching_count(n,E):
 G=[0]*n
 for a,b in E:G[a]|=1<<b;G[b]|=1<<a
 @lru_cache(None)
 def f(S):
  if not S:return 1
  a=(S&-S).bit_length()-1
  T=S^(1<<a);A=G[a]&T
  out=0
  while A:
   y=A&-A;A^=y;out+=f(T^y)
  return out
 return f((1<<n)-1)

def matching_key(E,r):
 return [(a,b,(min(r[a//2],r[b//2]),int(a//2!=b//2),i)) for i,(a,b) in enumerate(E)]

def exact_matching_replay():
 graphs=0;unique=0;tie_witnesses=0
 for k in (1,2,3):
  n=2*k;M=tuple((2*i,2*i+1) for i in range(k));extra=[e for e in combinations(range(n),2) if e not in M]
  for B in product((0,1),repeat=len(extra)):
   E=M+tuple(e for e,b in zip(extra,B) if b);goal=matching_count(n,E)==1
   assert any(survives(n,matching_key(E,r)) for r in permutations(range(k)))==goal
   for r in product(range(2),repeat=k):
    if survives(n,matching_key(E,r)):
     assert goal
     tie_witnesses+=1
   graphs+=1;unique+=goal
 return graphs,unique,tie_witnesses

def random_glue():
 R=Random(77356);cases=0;flag_changed=0;prune=0;threshold_tests=0
 for _ in range(10000):
  n=R.randint(4,15)
  I=list(range(n));R.shuffle(I)
  B=set(I[:R.randint(0,n-2)])
  V0=B|set(I[len(B):-2]);V1=B|set(I[-2:])
  score=lambda i:(R.randrange(4),R.randrange(2),i)
  A=[(u,v,score(i)) for i,(u,v) in enumerate(combinations(sorted(V0),2)) if R.random()<.30]
  C=[(u,v,score(1000+i)) for i,(u,v) in enumerate(combinations(sorted(V1),2)) if R.random()<.35]
  A1=compressed(n,A,B);C1=compressed(n,C,B)
  actual=survives(n,A+C)
  assert actual==(A1 is not None and C1 is not None and survives(n,A1+C1)),(A,C,B,A1,C1)
  if A1 is not None:
   prune+=len(forest(n,A)[0])-len(A1)
   flag_changed+=not actual and survives(n,C)
  if A1 is not None and C1 is not None:
   for s in {k for _,_,k in A+C}:
    assert partitions(n,A+C,B,s)==partitions(n,A1+C1,B,s)
    threshold_tests+=1
  cases+=1
 # Explicit: summary minimum selected, then outside heavy edge breaks it.
 A=[(0,1,(3,1,0)),(1,2,(1,0,1)),(2,3,(2,1,2))]
 C=[(0,3,(2,1,3))];B={0,3}
 assert compressed(4,A,B)==[(0,3,(1,0,1))]
 assert survives(4,A) and not survives(4,A+C)
 # Minimum nonselected, even with hidden selected rank in the path, stays good.
 A=[(0,1,(3,1,0)),(1,2,(1,1,1)),(2,3,(2,0,2))]
 assert compressed(4,A,B)==[(0,3,(1,1,1))]
 assert survives(4,A+C)
 return cases,threshold_tests,prune,flag_changed

if __name__=='__main__':
 print('URM exact exhaustive four/six endpoint graphs incl rank ties:',exact_matching_replay())
 print('Gluings/threshold matrices/pruned edges/new rejection:',random_glue())
