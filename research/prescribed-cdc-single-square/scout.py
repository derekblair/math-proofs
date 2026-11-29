import itertools, random

def tree(n,R):
 # n fixed leaves 0..n−1. Uniform labelled cladograms under independent uniform insertions.
 E=[(n,0),(n,1),(n,2)]
 for i in range(3,n):
  j=R.randrange(len(E));u,v=E[j];w=n+i-2
  E[j]=(u,w);E += [(v,w),(i,w)]
 return E

def orderings(E,n):
 N=2*n-2;A=[[]for k in range(N)]
 for u,v in E:A[u].append(v);A[v].append(u)
 def f(u,v):
  if v<n:yield (v,);return
  a,b=(q for q in A[v]if q!=u)
  for x,y in itertools.product(f(v,a),f(v,b)):
   yield x+y;yield y+x
 # Two opposite global leaf orders are equivalent with reversal of all S circles.
 for p in f(0,A[0][0]):
  if p[0]<p[-1]:yield (0,)+p

def edge_splits(E,n):
 A=[[]for _ in range(2*n-2)]
 for u,v in E:A[u].append(v);A[v].append(u)
 def rec(u,v):
  if v<n:return 1<<v
  return sum(rec(v,w)for w in A[v]if w!=u)
 return [rec(u,v)for u,v in E]
def uses(S):
 n=sum(map(len,S));C=[None]*n
 for eps in itertools.product((0,1),repeat=len(S)):
  C=[None]*n
  for c,z in zip(S,eps):
   for p,u in enumerate(c):C[u]=c[(p+(1 if z else -1))%len(c)]
  yield tuple(C)
def check(E,S,certificate=False):
 n=sum(map(len,S));splits=edge_splits(E,n);taus=list(uses(S)); mask=(1<<n)-1
 no=0
 for p in orderings(E,n):
  no+=1; s=[None]*n
  for u,v in zip(p,p[1:]+p[:1]):s[u]=v
  # For leaf edge to v only the contour segment entering and leaving v can hit it.
  ss=[(p[i-1],p[i])for i in range(n)]
  for c in splits:
   if min(c.bit_count(),n-c.bit_count())==1:continue
   pair=tuple(u for u,v in zip(p,p[1:]+p[:1])if ((c>>u)^(c>>v))&1)
   assert len(pair)==2
   ss.append(pair)
  for t in taus:
   lab=[-1]*n; good=True;nc=0
   for u in range(n):
    if lab[u]>=0:continue
    a=u;sz=0;nc+=1
    while lab[a]<0:lab[a]=u;sz+=1;a=t[s[a]]
   if all(lab[u]!=lab[v]for u,v in ss):
    return (p,t,nc) if certificate else True
 return (no,len(taus)) if certificate else False
if __name__=='__main__':
 R=random.Random(87241)
 for k,n in [(4,12),(3,9),(2,6),(1,6),(4,13)]:
  for i in range(30):
   P=list(range(n));R.shuffle(P);S=[P[3*j:3*j+3] for j in range(k-1)]+[P[3*(k-1):]]
   E=tree(n,R)
   if not check(E,S):
    print('FALSIFIER',k,n,i,E,S,check(E,S,True),flush=True);break
  else:print('all pass',k,n,flush=True)
