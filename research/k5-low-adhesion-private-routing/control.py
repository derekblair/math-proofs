from itertools import product,combinations
from collections import defaultdict
from random import Random
rng=Random(730158)
def key(a,b):return tuple(sorted((a,b)))
G=list(combinations(range(5),2))
def fixture(kind,Case):
 k=3+Case%3; E=tuple((4,i) for i in range(k+1));bags=[];idx=0
 existing=[[(r,100+r)] for r in range(4)] # just unique shared seeds
 for j in range(k):
  B=set()
  for r in range(4):
    for i in range(2):
      B.add((r,10000*j+10*r+i))
  if kind==0:
    B|={(0,100),(0,101)}
  elif kind==1:
    B|={(0,100),(1,101),(2,102)}
  else:
    if j==0:B|={v[0] for v in existing}
    else:B|={existing[(j-1)%4][0]}
  bags.append(B)
 # Star tree, center 0.
 union=sorted(set().union(*bags)); Roles=[[u for u in union if u[0]==r] for r in range(4)]+[E]
 def draw():return rng.randrange(-4,5)
 W={key(a,b):draw() for S in bags for a,b in combinations(sorted(S),2) if a[0]!=b[0]}
 # Test private candidate behavior: shared labels may see many E but private ones route a sparse shortlist.
 members={u:[j for j,B in enumerate(bags) if u in B] for u in union}
 for u in union:
   for e in E:
     if e[1]==0 or len(members[u])>1 or e[1]-1 in members[u] or (kind==2 and rng.randrange(5)==0):
       W[key(u,e)]=draw()
 U={u:draw() for u in union+list(E)}
 return Roles,bags,W,U,members
def weight(T,edges,U):
 z=1
 for u in T:z*=U[u]
 for i,j in G:z*=edges.get(key(T[i],T[j]),0)
 return z
def verify(f):
 V,B,W,U,mem=f
 core=[{} for b in B]; allowed=Counter_()
 for (a,b),z in W.items():
  if b[0]==4:continue
  aa,bb=mem[a][0],mem[b][0]
  dep=max(aa,bb) # top either root 0 or unique star leaf
  assert a in B[dep] and b in B[dep]
  core[dep][a,b]=z
 for i in range(1,len(B)):
  assert len(B[0]&B[i])<=3
  for a,b in combinations(sorted(B[0]&B[i]),2):
   if (a,b) in W:assert (a,b) not in core[i];core[i][a,b]=W[a,b];allowed['adhesionCopies']+=1
 full=0
 for T in product(*V):
  val=weight(T,W,U)
  full+=val
  if all(key(T[i],T[j]) in W for i,j in G if j<4):
   hits=[i for i,b in enumerate(B) if set(T[:4])<=b]
   assert len(hits)==1
 compact=0
 for i,b in enumerate(B):
  boundary={u for u in b if len(mem[u])>1}; priv=b-boundary
  candidates=[e for e in V[4] if any(key(u,e) in W for u in priv)]
  if len(boundary)>3:
   candidates=V[4];allowed['fallbackBags']+=1
  allowed['fullE']+=sum(key(u,e) in W for u in b for e in V[4])
  filtered=dict(core[i])
  for (u,v),z in W.items():
   if u in b and v in b:assert filtered[(u,v)]==z
  for u,e in product(b,candidates):
   if key(u,e) in W:filtered[key(u,e)]=W[key(u,e)];allowed['keptE']+=1
  role=[[u for u in b if u[0]==r] for r in range(4)]
  # Use three differing paired-axis orientations in bags; independent of original direct loops.
  P=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))[i%3]
  (a,j),(c,d)=P
  for x,y,w,z,e in product(role[a],role[j],role[c],role[d],candidates):
    T=[0]*5
    for i0,h in zip([a,j,c,d,4],[x,y,w,z,e]):T[i0]=h
    compact+=weight(T,filtered,U)
 assert compact==full
 allowed['nonzero']+=bool(full)
 return allowed
from collections import Counter as Counter_
Z=Counter_()
for kind in range(3):
 for case in range(12):
  Z.update(verify(fixture(kind,case)))
assert Z['nonzero'] and Z['fallbackBags'] and Z['keptE']<Z['fullE'] and Z['adhesionCopies']
print(dict(fixtures=36,**Z))
