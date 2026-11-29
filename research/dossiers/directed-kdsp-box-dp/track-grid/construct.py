from heapq import heappush,heappop
import sys

def core(s):
 n=s*s; V=8*n
 o=lambda e,t,b:2*(e*n+t)+b
 E=[];P=[];ports=[[] for _ in range(4)]
 for i in range(4):
  a,b=(i-1)%4,i
  if i:
   word=[v for t in range(n) for v in (o(a,t,1),o(b,t,0))]
  else:
   word=[o(a,t,1) for t in range(s)]
   word += [v for t in range(s,n) for v in (o(a,t,1),o(b,t-s,0))]
   word += [o(b,t,0) for t in range(n-s,n)]
  if i%2:word.reverse()
  u,v=V+2*i,V+2*i+1
  p=[u,*word,v];P.append(p)
  E += [(x,y,1,i) for x,y in zip(p,p[1:])]
  ports[i] = [(x^1,q) for q,x in enumerate(word,1)]
  E += [(u,x,w,i) for x,w in ports[i]]
  E += [(x,v,2*n+1-w,i) for x,w in ports[i]]
 return V+8,E,P,ports

def protect(s,V,E,P,ports):
 n=s*s; S=2*n+4; W=[p[:] for p in P];K=[]
 spokes={(P[i][0],v) for i in range(4) for v,_ in ports[i]}
 K=[(u,v,w*S,i) for u,v,w,i in E if (u,v) not in spokes]
 for i in range(4):
  aa,at,bs,bt,x,y=range(V,V+6);V+=6
  G=[]
  for p,w in ports[i]:
   g=V;V+=1;G.append(g)
   K.extend([(P[i][0],g,1,i),(g,p,S*w-1,i)])
  j,k=4+2*i,5+2*i
  a=[aa,*G,at];W.append(a);W.append([bs,x,bt])
  K.extend((u,v,1,j) for u,v in zip(a,a[1:]))
  K.extend([(aa,x,1,j),(x,y,1,j),(y,at,2*n-1,j),
            (bs,x,1,k),(x,bt,1,k),(bs,y,1,k),(y,bt,1,k)])
 return V,K,W

def verify(s,V,E,P,protected):
 n=s*s
 A=[[] for _ in range(V)];B=[[] for _ in range(V)]
 for x,y,w,i in E:A[x].append((y,w));B[y].append((x,w))
 def dijk(A,s):
  d={s:0};Q=[(0,s)]
  while Q:
   a,x=heappop(Q)
   if a!=d[x]:continue
   for y,w in A[x]:
    b=a+w
    if b<d.get(y,1<<120):d[y]=b;heappush(Q,(b,y))
  return d
 allv=[];labels=[];mandatory=[];counts=[];allp=[]
 for i,p in enumerate(P):
  d=dijk(A,p[0]);r=dijk(B,p[-1]);L=d[p[-1]]
  vals=set();opt=[[] for _ in range(V)]
  for u,v,w,j in E:
   ok=d.get(u,1<<120)+w+r.get(v,1<<120)==L
   assert ok==(i==j)
   if ok:vals.update([u,v]);opt[u].append(v)
  assert all(v in opt[u] for u,v in zip(p,p[1:]))
  Ls=sorted(vals,key=d.__getitem__);F=[0]*V;G=[0]*V;F[p[0]]=1;G[p[-1]]=1
  for u in Ls:
   for v in opt[u]:F[v]+=F[u]
  for u in reversed(Ls):
   for v in opt[u]:G[u]+=G[v]
  if i>=4:assert F[p[-1]]==2
  else: assert F[p[-1]]==2*n+1
  mandatory.append({u for u in vals if F[u]*G[u]==F[p[-1]]})
  allv.append(vals);labels.append(d);counts.append(F[p[-1]])
 for i in range(len(P)):
  for j in range(i+1,len(P)):
   want=(j<4 and (j-i)%4 in (1,3)) or (i<4 and j==4+2*i) or (i>=4 and i%2==0 and j==i+1)
   assert bool(allv[i]&allv[j])==want
   assert not ((allv[i]&mandatory[j])|(allv[j]&mandatory[i]))
 assert len(set.union(*(set(p) for p in P)))==sum(map(len,P))
 ed=set()
 for i in range(4):
  events=[v//2 for v in(P[i] if i%2==0 else P[i][::-1]) if v<8*n]
  ed.update(zip(events,events[1:]))
 for i in range(4):
  j=(i+1)%4;sg=(-1)**i
  levels=[]
  for z in range(n):
   v=2*(i*n+z)
   a=sg*(labels[i][v]-labels[j][v]);b=sg*(labels[i][v+1]-labels[j][v+1]);assert a==b
   levels.append(a)
  assert all(a<b for a,b in zip(levels,levels[1:]))
  ed.update((i*n+z,i*n+z+1) for z in range(n-1))
 for z in range(n):
  assert all((i*n+z,(i+1)*n+z) in ed for i in range(3))
  if z>=s:assert (3*n+z,z-s) in ed
 Q=[set() for _ in range(4*n)];R=[set() for _ in Q]
 for a,b in ed:Q[a].add(b);R[b].add(a)
 def reach(A):
  W=[0];seen={0}
  for u in W:
   for v in A[u]:
    if v not in seen:seen.add(v);W.append(v)
  return len(seen)
 assert reach(Q)==reach(R)==4*n
 reduced={tuple(sorted((u%n,v%n))) for u,v in ed if u%n!=v%n}
 assert all((u,u+1) in reduced for u in range(n-1) if u%s!=s-1)
 assert all((u,u+s) in reduced for u in range(n-s))
 print(s,V,len(E),len(P),len(ed),4*n,'grid minor side',s,'protected',protected)

if __name__=='__main__':
 for s in map(int,sys.argv[1:] or ('2','3','6','15','50')):
  assert s>=2
  V,E,P,ports=core(s)
  verify(s,V,E,P,False)
  V,E,P=protect(s,V,E,P,ports)
  verify(s,V,E,P,True)
