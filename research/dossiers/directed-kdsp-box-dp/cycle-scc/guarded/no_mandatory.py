import sys,json
from heapq import heappush,heappop
from force import guard

def fortify(f):
 n=f['N'];E=[x[:] for x in f['edges']];W=[w[:] for w in f['witness']]
 escapes=[]
 for i,a in enumerate(W[4:12],4):
  x,y,s,t=n,n+1,n+2,n+3;n+=4
  z=len(W);W.append([s,x,t]);length=len(a)-1;assert length>=3
  E += [[a[0],x,1,[i]],[x,y,1,[i]],[y,a[-1],length-2,[i]],
        [s,x,1,[z]],[x,t,1,[z]],[s,y,1,[z]],[y,t,1,[z]]]
  escapes.append((x,y))
 return dict(N=n,edges=E,witness=W,escapes=escapes,guard_sets=f['guard_sets'])

def verify(f):
 N=f['N'];E=f['edges'];P=f['witness'];k=len(P)
 A=[[] for _ in range(N)];B=[[] for _ in range(N)]
 for u,v,w,O in E:A[u].append((v,w));B[v].append((u,w))
 def dist(G,s):
  d={s:0}; Q=[(0,s)]
  while Q:
   w,u=heappop(Q)
   if w!=d[u]:continue
   for v,z in G[u]:
    if w+z<d.get(v,1<<120):d[v]=w+z;heappush(Q,(w+z,v))
  return d
 V=[];M=[];dag=[]
 for i,p in enumerate(P):
  s,t=p[0],p[-1];d,r=dist(A,s),dist(B,t);l=d[t]
  W=set();J=[[] for _ in range(N)]
  for u,v,w,O in E:
   yes=d.get(u,1<<100)+w+r.get(v,1<<100)==l;assert yes==(i in O)
   if yes:W.update((u,v));J[u].append(v)
  assert all(v in J[u] for u,v in zip(p,p[1:]))
  L=sorted(W,key=d.__getitem__);F=[0]*N;G=[0]*N;F[s]=1;G[t]=1
  for u in L:
   for v in J[u]:F[v]+=F[u]
  for u in reversed(L):
   for v in J[u]:G[u]+=G[v]
  assert F[t]==G[s] and F[t]>0
  if i>=4:assert F[t]==2
  V.append(W);M.append({v for v in W if F[v]*G[v]==F[t]});dag.append(J)
 for i in range(k):
  for j in range(i+1,k):
   H=(j<4 and (j-i)%4 in(1,3)) or (i<4<=j<12 and f['guard_sets'][j-4][0]==i) or (4<=i<12 and j==i+8)
   assert bool(V[i]&V[j])==H
   assert not((M[i]&V[j])|(M[j]&V[i]))
  if 4<=i<12:
   x,y=f['escapes'][i-4]
   assert all(b in dag[i][a] for a,b in ((P[i][0],x),(x,y),(y,P[i][-1])))
   b=P[8+i]
   assert set(dag[8+i][b[0]])=={x,y}
   assert all(dag[8+i][v]==[b[-1]] for v in (x,y))
 assert len(set.union(*(set(w) for w in P)))==sum(map(len,P))
 print(N,len(E),k,'exact supports; unique core, no individually mandatory shared site')
if __name__=='__main__':
 f=guard(json.load(open(sys.argv[1])));verify(fortify(f))
