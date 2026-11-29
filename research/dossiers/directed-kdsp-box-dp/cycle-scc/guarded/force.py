from collections import defaultdict
from heapq import heappush,heappop
import json,sys

def guard(base):
 n=base['N']; W=base['witness']; E=base['edges']
 cut=defaultdict(list)
 for a,b,w,own in E:
  assert len(own)==1
  i,=own
  if a in W[i] and (a,b) not in set(zip(W[i],W[i][1:])):
   cut[i,a].append((a,b,w))
 assert len(cut)==8 and all(sum(i==j for j,t in cut)==2 for i in range(4))
 targets={e for group in cut.values() for e in group}
 S=4+max(map(len,cut.values()))
 edges=[[a,b,w*S,own] for a,b,w,own in E if (a,b,w) not in targets]
 ids=list(range(4)); chosen=[list(p) for p in W]; sets=[]
 for (i,t),outs in sorted(cut.items()):
  l=len(ids);ids.append(l);src=n;n+=1
  g=[]
  for a,b,w in outs:
   assert a==t
   z=n;n+=1;g.append(z)
   edges.extend([[a,z,1,[i]],[z,b,w*S-1,[i]]])
  sink=n;n+=1;Q=[src]+g+[sink]
  for u,v in zip(Q,Q[1:]):edges.append([u,v,1,[l]])
  chosen.append(Q);sets.append([i,sorted(g)])
 return dict(N=n,edges=edges,witness=chosen,guard_sets=sets,old_vertices=base['N'],old=base,scale=S)

def verify(f):
 n=f['N']; E=f['edges']; k=len(f['witness'])
 def dist(Q,s):
  d={s:0}; pq=[(0,s)]
  while pq:
   cost,u=heappop(pq)
   if cost!=d[u]:continue
   for v,w in Q[u]:
    a=cost+w
    if a<d.get(v,1<<120):d[v]=a;heappush(pq,(a,v))
  return d
 A=[[] for _ in range(n)];B=[[] for _ in range(n)]
 for u,v,w,O in E:A[u].append((v,w));B[v].append((u,w))
 OA=[[] for _ in range(f['old_vertices'])];OB=[[] for _ in OA]
 for u,v,w,O in f['old']['edges']:OA[u].append((v,w));OB[v].append((u,w))
 V=[];DG=[]
 for i,W in enumerate(f['witness']):
  p,q=dist(A,W[0]),dist(B,W[-1]);L=p[W[-1]];J=[[] for _ in range(n)];V0=set()
  if i<4:
   assert {u:w for u,w in p.items() if u<f['old_vertices']}=={u:f['scale']*w for u,w in dist(OA,W[0]).items()}
   assert {u:w for u,w in q.items() if u<f['old_vertices']}=={u:f['scale']*w for u,w in dist(OB,W[-1]).items()}
  for u,v,w,O in E:
   good=p.get(u,1<<120)+w+q.get(v,1<<120)==L
   assert good==(i in O),(i,u,v,w,O)
   if good:J[u].append(v);V0.update([u,v])
  V.append(V0);DG.append(J)
 assert len(set.union(*(set(w) for w in f['witness'])))==sum(map(len,f['witness']))
 for i,j in [(i,j) for i in range(k) for j in range(i+1,k)]:
  expect=(j<4 and (j-i)%4 in (1,3)) or (i<4<=j and f['guard_sets'][j-4][0]==i)
  assert bool(V[i]&V[j])==expect
 for i,w in enumerate(f['witness']):
  allowed=lambda v:i>=4 or v<f['old_vertices']
  for u,v in zip(w,w[1:]):assert [t for t in DG[i][u] if allowed(t)]==[v]
  assert not any(allowed(t) for t in DG[i][w[-1]])
 print(n,len(E),k,'exact supports; unique disjoint tuple, C4 plus leaves')
if __name__=='__main__':
 f=guard(json.load(open(sys.argv[1])));verify(f)
