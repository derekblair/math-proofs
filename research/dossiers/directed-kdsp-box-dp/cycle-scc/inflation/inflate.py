from collections import Counter
from heapq import heappush,heappop
import json,sys

def dijkstra(vertices,edges,s,back=False):
 A=[[] for _ in range(vertices)]
 for u,v,w,o in edges:
  if back:u,v=v,u
  A[u].append((v,w))
 d={s:0};Q=[(0,s)]
 while Q:
  q,a=heappop(Q)
  if q!=d[a]:continue
  for b,w in A[a]:
   z=q+w
   if z<d.get(b,1<<120):d[b]=z;heappush(Q,(z,b))
 return d

def old():
 p=json.load(open(sys.argv[1]));es=p['edges'];R=p['R'];N=8*R+16
 supports=[{v for a,b,w,O in es if i in O for v in (a,b)} for i in range(4)]
 Ds=[];Ps=[];Ws=[]
 for i in range(4):
  s=8*R+2*i;t=s+1
  d=dijkstra(N,es,s);back=dijkstra(N,es,t,True);L=d[t]
  assert all((i in O)==(d.get(a,1<<120)+w+back.get(b,1<<120)==L) for a,b,w,O in es)
  Ds.append(d)
  dd=[min(d.get(v,L),L) for v in range(N)]
  cv=lambda v:N if v in supports[i] else v
  Q={cv(v):set() for v in range(N)}
  for a,b,w,O in es:
   if dd[b]-dd[a]==w and cv(a)!=cv(b):Q[cv(a)].add(cv(b))
  indeg=Counter(v for vs in Q.values() for v in vs)
  order=[v for v in Q if indeg[v]==0]
  for v in order:
   for u in Q[v]:
    indeg[u]-=1
    if indeg[u]==0:order.append(u)
  assert len(order)==len(Q)
  rank={v:t0 for t0,v in enumerate(order)}
  Ps.append([(N+1)*dd[v]+rank[N]-rank[cv(v)] for v in range(N)])
  adj=[[] for _ in range(N)]
  for a,b,w,O in es:
   if i in O:adj[a].append(b)
  def words(a,pre):
   if a==t:yield pre+(a,)
   for b in adj[a]:yield from words(b,pre+(a,))
  mandatory={8*z+2*i for z in range(R)}|{8*z+2*((i-1)%4)+1 for z in range(R)}
  Ws.append(next(w for w in words(s,()) if mandatory<=set(w)))
 return p,N,supports,Ds,Ps,Ws

def inflate(p,N,supports,Ds,Ps,Ws,L):
 used=Counter(v for w in Ws for v in w)
 forbidden={22,33,25,14,16,35,27,8,18,37,29,10,20,39,31,12}
 forbidden|={z for w in Ws for z in ([v for v in w if v<8*p['R']][0],[v for v in w if v<8*p['R']][-1])}
 seams=[supports[i]&supports[(i+1)%4] for i in range(4)]
 def lev(i,v):return Ds[i][v]-Ds[(i+1)%4][v]
 ev,site=next((i,v) for i,A in enumerate(seams) for v in sorted(A)
    if used[v]==1 and v not in forbidden and sum(used[u] for u in A if lev(i,u)==lev(i,v))==1)
 owner=next(i for i,w in enumerate(Ws) if site in w)
 assert owner in (ev,(ev+1)%4)
 assert all(len(o)==1 for a,b,w,o in p['edges'])
 C=[site]+list(range(N,N+L-1));index={v:i for i,v in enumerate(C)}
 scale=4*L+1; PP=lambda i,v:scale*Ps[i][site if v in index else v]+(2 if i==owner else 1)*index.get(v,0)
 E=[]
 for a,b,w,[i] in p['edges']:
  As=([C[-1]] if i==owner else C) if a==site else [a]
  Bs=([C[0]] if i==owner else C) if b==site else [b]
  for u in As:
   for v in Bs:
    E.append([u,v,PP(i,v)-PP(i,u),[i]])
 E.extend([u,v,2,[owner]] for u,v in zip(C,C[1:]))
 assert all(w>0 and all(PP(j,v)-PP(j,u)<=w-(j not in O) for j in range(4)) for u,v,w,O in E)
 W=[list(x for v in w for x in (C if v==site else [v])) for w in Ws]
 return dict(R=p['R'],N=N+L-1,edges=E,witness=W,split_site=site,clones=C,owner=owner)
if __name__=='__main__':
 p,N,V,D,P,W=old()
 L=int(sys.argv[2])
 assert L>=1
 print(json.dumps(inflate(p,N,V,D,P,W,L),separators=(',',':')))
