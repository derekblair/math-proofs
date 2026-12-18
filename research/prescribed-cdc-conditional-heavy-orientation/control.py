from collections import defaultdict,deque
from heavy import E,C
edges=[];colors=[];mark={};track=[];shaft=[];pend=[]
def edge(a,b,x):
 edges.append((a,b));colors.append(x);return len(edges)-1
def site(z,x):
 k=len(shaft);prior=pend[-1][1] if pend else 2
 out=x^prior;assert x in (1,2,3) and out
 shaft.append(k)
 edge(k-1 if k else 100,k,prior)
 pend.append((z,out))
def addpair(a,b,g):
 assert pend[-1][1]==2 and g in (1,3)
 site(a,g);site(b,g)
# Preallocate conspicuously separate vertices by using leaf IDs 100+.
for uv in E:site(uv,1)
D=[0]*6
for a,b in E:D[a]^=2;D[b]^=3
D[0]^=2;D[1]^=2
for k in range(5):
 if D[k]&2:addpair(k,5,3)
 if (D[k]&1)^(D[k]>>1):addpair(k,5,1)
assert pend[-1][1]==2
for _ in range(4):
 for a in range(6):site(a,1)
edge(shaft[-1],101,2);mark[100]=mark[101]=5
i=102
def new():
 global i
 j=i;i+=1;return j
for s,(z,_) in enumerate(pend):
 c=colors[s]^(pend[s][1])
 if isinstance(z,int):
  leaf=new();edge(s,leaf,c);mark[leaf]=z
 else:
  st,v=new(),new()
  k=edge(s,st,c);p=edge(st,v,2);mark[v]=z[0]
  w=new();q=edge(st,w,3);mark[w]=z[1]
  track.append((k,p,q))
assert len(shaft)<100 and len(track)==len(E)
def collapsed(z):return 1000+mark[z] if z in mark else z
def xorcheck():
 X=defaultdict(int)
 for (a,b),c in zip(edges,colors):X[collapsed(a)]^=c;X[collapsed(b)]^=c
 return {k:v for k,v in X.items() if v}
assert xorcheck()=={1000:2,1001:2}
# Robustness via exact original cut DP independent of the four full intervals.
adj=defaultdict(set)
for a,b in edges:adj[a].add(b);adj[b].add(a)
def cut(a,p,x):
 if a in mark:return (999,0) if x>>mark[a]&1 else (0,999)
 K=[cut(b,a,x) for b in adj[a] if b!=p]
 return (sum(min(u,v+1) for u,v in K),sum(min(u+1,v) for u,v in K))
assert min(min(cut(0,-1,x)) for x in range(1,63))>=4
def toggle(n):
 _,a,b=track[n];colors[a],colors[b]=colors[b],colors[a]
r=0
for a,b in E:r^=1<<a
target=C[r]
for n in range(len(E)):
 if target>>n&1:toggle(n)
assert xorcheck()=={1000:2,1001:2}
def path(G,s,t):
 A=defaultdict(list)
 for i,x,y in G:A[x].append((y,i));A[y].append((x,i))
 p={s:None};W=deque([s])
 while W and t not in p:
  x=W.popleft()
  for y,i in A[x]:
   if y not in p:p[y]=(x,i);W.append(y)
 assert t in p
 S=[];x=t
 while x!=s:x,i=p[x];S.append(i)
 return S
Q=path([(i,collapsed(a),collapsed(b)) for i,(a,b) in enumerate(edges) if colors[i] in (1,2)],1000,1001)
for i in Q:colors[i]^=3
assert xorcheck()=={1000:1,1001:1}
U=[(i,u,v) for i,(u,v) in enumerate(E) if track[i][0] not in Q]
R=path(U,0,1)
assert all(colors[track[k][0]]==1 for k in R)
for n in R:toggle(n)
assert not xorcheck()
print('actual robust six hard defect: selected signatures distinct, all eight stems equal initially, then full path-and-forest repair')
