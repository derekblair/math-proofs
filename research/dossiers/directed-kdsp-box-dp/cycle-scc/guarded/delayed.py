import json,sys
from heapq import heappush,heappop
from force import guard

def extend(f,depth):
 assert depth>=1
 N=f['N'];P=[w[:] for w in f['witness']];E=[a[:] for a in f['edges']]
 arms=[];alternatives=[];out=set()
 for inner in range(4,12):
  arm=[inner]
  A=P[inner]
  old_s,old_t=A[0],A[-1]
  old_len=len(A)-1
  for step in range(depth):
   a,b,s,t=N,N+1,N+2,N+3;N+=4
   outer=len(P);arm.append(outer)
   assert old_len>=3
   E += [[old_s,a,1,[inner]],[a,b,1,[inner]],[b,old_t,old_len-2,[inner]]]
   E += [[s,a,1,[outer]],[a,t,2,[outer]],[s,b,1,[outer]],[b,t,2,[outer]]]
   alternatives.append((inner,outer,(old_s,a,b,old_t),(s,a,t),(s,b,t)))
   P.append([s,a,t]); old_s,old_t,old_len=s,t,3
   inner=outer
  arms.append(arm)
  out.add(inner)
 return dict(N=N,edges=E,witness=P,arms=arms,alternatives=alternatives,old=f,last=sorted(out))

def verify(f):
 N=f['N'];P=f['witness'];E=f['edges'];k=len(P)
 A=[[] for _ in range(N)];B=[[] for _ in A]
 for u,v,w,O in E:A[u].append((v,w));B[v].append((u,w))
 def dist(H,s):
  d={s:0}; Q=[(0,s)]
  while Q:
   w,u=heappop(Q)
   if w!=d[u]:continue
   for v,b in H[u]:
    if w+b<d.get(v,1<<100):d[v]=w+b;heappush(Q,(w+b,v))
  return d
 def count(W,J,s,t,d):
  F=[0]*N;G=[0]*N;F[s]=1;G[t]=1
  order=sorted(W,key=d.__getitem__)
  for a in order:
   for b in J[a]:F[b]+=F[a]
  for a in reversed(order):
   for b in J[a]:G[a]+=G[b]
  return F[t],{v for v in W if F[v]*G[v]==F[t]}
 V=[];M=[];Js=[]
 for i,w in enumerate(P):
  fwd,back=dist(A,w[0]),dist(B,w[-1]);L=fwd[w[-1]]
  W=set();J=[[] for _ in A]
  for u,v,d,O in E:
   good=fwd.get(u,1<<100)+d+back.get(v,1<<100)==L
   assert good==(i in O)
   if good:W.update((u,v));J[u].append(v)
  a,forced=count(W,J,w[0],w[-1],fwd)
  assert a>0
  if i>=4:assert a==(2 if i<12 or i in f['last'] else 3)
  assert all(v in J[u] for u,v in zip(w,w[1:]))
  V.append(W);M.append(forced);Js.append(J)
 expected={(0,1),(1,2),(2,3),(0,3)}
 for arm,(core,_) in zip(f['arms'],f['old']['guard_sets']):
  expected.add((core,arm[0]));expected.update(zip(arm,arm[1:]))
 for i in range(k):
  for j in range(i+1,k):
   assert bool(V[i]&V[j])==((i,j) in expected)
   assert not((M[i]&V[j])|(M[j]&V[i]))
 escapes={}
 for i,j,escape,x,y in f['alternatives']:
  assert set(escape[1:-1])==set(x[1:-1])|set(y[1:-1])
  for k0,w in [(i,escape),(j,x),(j,y)]:
   assert all(v in Js[k0][u] for u,v in zip(w,w[1:]))
  escapes[i]=escape
 def disjoint(Q):return len(set.union(*(set(q) for q in Q)))==sum(map(len,Q))
 assert disjoint(P)
 # Explicit counter-witness against forcing the inner guards in any induced
 # demand subproblem excluding one label from a chosen arm.
 for arm in f['arms']:
  for missing in range(1,len(arm)):
   Q={i:w for i,w in enumerate(P) if i!=arm[missing]}
   for i in arm[:missing]:Q[i]=escapes[i]
   assert disjoint(list(Q.values()))
 print(N,len(E),len(P),len(f['arms'][0])-1,'exact, all guards globally forced yet avoidable with any needed arm label omitted')
if __name__=='__main__':
 f=guard(json.load(open(sys.argv[1])));verify(extend(f,int(sys.argv[2])))
