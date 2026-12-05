import json,sys
from heapq import heappush,heappop
from collections import Counter
f=json.load(open(sys.argv[1]));R=f['R'];E=f['edges'];N=f.get('N',8*R+16)
def S(i):return 8*R+2*i
def T(i):return S(i)+1
def X(i,t):return 8*t+2*(i%4)
def Y(i,t):return X(i,t)+1
D=[];V=[];A=[];paths=[]
def dijk(s,A):
 d={s:0};pq=[(0,s)]
 while pq:
  du,u=heappop(pq)
  if d[u]!=du:continue
  for v,w in A[u]:
   x=du+w
   if x<d.get(v,1<<100):d[v]=x;heappush(pq,(x,v))
 return d
G=[[] for _ in range(N)];Gr=[[] for _ in range(N)]
for u,v,w,_ in E:
 G[u].append((v,w));Gr[v].append((u,w))
def reach(A,s):
 Q=[s];seen={s}
 for u in Q:
  for v in A[u]:
   if v not in seen:seen.add(v);Q.append(v)
 return seen
for i in range(4):
 d=dijk(S(i),G);r=dijk(T(i),Gr);L=d[T(i)];D.append(d)
 J=[[] for _ in range(N)];verts=set()
 for u,v,w,O in E:
  yes=d.get(u,1<<100)+w+r.get(v,1<<100)==L
  assert yes==(i in O)
  if yes:J[u].append(v);verts.update((u,v))
 V.append(verts);A.append(J)
 def words(u):
  if u==T(i):yield (u,)
  for v in J[u]:
   for w in words(v):yield (u,)+w
 paths.append(list(words(S(i))) if 'witness' not in f else [tuple(f['witness'][i])])
assert all(bool(V[i]&V[j])==(i!=j and ((i-j)%4 in (1,3))) for i in range(4) for j in range(4) if i!=j)
seams=[V[i]&V[(i+1)%4] for i in range(4)]
Aunion=set.union(*seams)
assert Aunion==set(range(8*R))|set(f.get('clones',[]))
def analysis(p):
 # Each fixture seam coordinate is injective or the level-event can have multiple positions.
 vals={}
 for i in range(4):
  for v in seams[i]:
   vals[v]=(i,(-1)**i*(D[i][v]-D[(i+1)%4][v]))
 n=sorted({vals[v] for q in p for v in q if v in vals});I={x:i for i,x in enumerate(n)}
 B=[set() for _ in n];Br=[set() for _ in n]
 def arc(u,v):
  if u==v:return
  B[u].add(v);Br[v].add(u)
 for q in p:
  i=(q[0]-8*R)//2
  s=[I[vals[v]] for v in(q if i%2==0 else q[::-1]) if v in vals]
  for u,v in zip(s,s[1:]):arc(u,v)
 for i in range(4):
  c=[q for q in range(len(n)) if n[q][0]==i]
  for u,v in zip(c,c[1:]):arc(u,v)
 all_s=set(range(len(n)));components=[]
 while all_s:
  x=min(all_s); Scc=reach(B,x)&reach(Br,x);components.append(Scc);all_s-=Scc
 def check(Scc):
  if len(Scc)<2:return None
  for i in range(4):
   s=[v for v in p[i] if v in vals and I[vals[v]] in Scc]
   if not s:return False
   U=reach(A[i],s[0]);Q=[(u,v) for u in range(N) for v in A[i][u]];J=[set() for _ in range(N)]
   for u,v in Q:J[v].add(u)
   W=U & reach(J,s[-1])
   L={v for v in p[(i-1)%4] if v in seams[(i-1)%4] and v in W and I[vals[v]] in Scc}
   R={v for v in p[(i+1)%4] if v in seams[i] and v in W and I[vals[v]] in Scc}
   if not any(reach(A[i],z)&R for z in L) or not any(reach(A[i],z)&L for z in R):return False
  return True
 return sorted((len(s),check(s)) for s in components)
witness=tuple(next(p for p in paths[i] if all(X(i,t) in p and Y(i-1,t) in p for t in range(R))) for i in range(4))
if 'witness' in f:
 for i,w in enumerate(witness):
  assert w[0]==S(i) and w[-1]==T(i)
  assert all(v in A[i][u] for u,v in zip(w,w[1:]))
assert len(set.union(*(set(w) for w in witness)))==sum(map(len,witness))
named=analysis(witness)
if 'clones' in f: assert named==[(45+len(f['clones']),True)],named
print('designated witness',named,'paths loaded',list(map(len,paths)))
if "--single" in sys.argv: quit()
stats=Counter()
def explore(p,used):
 if len(p)==4:
  z=analysis(p);stats['all']+=1;stats['has_bad_scc']+=any(a for k,a in z)
  stats['fully_acyclic']+=all(k==1 for k,a in z)
  return
 for w in paths[len(p)]:
  sw=set(w)
  if not used&sw:explore(p+[w],used|sw)
explore([] , set());print(stats)
