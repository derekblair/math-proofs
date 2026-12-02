from geom import *
from glue_large import extend
P=dict(P=(5,0),Q=(5,1),H=(6,0),U=(6,4),B=(7,0),C=(7,3),J=(8,1),O=(8,2),N=(9,0),M=(9,1),X=(10,0))
def pair(a,b,t):
 d,m=P[a];e,n=P[b];return t<=min(m,n) and 2-t<=min(d-m,e-n) and not target(d+e-2,m+n-t)
def ok(a,b):return any(pair(a,b,t) for t in range(3))
def base(a,b):
 if not(ok('X',a) and ok('X',b) and ok(a,b)):return
 T=(10,P[a][0],P[b][0]); R=[(0,1,2)]*2
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 A=F[1]-F[0];B=F[2]-F[0]
 CY=cycles(G)
 for H,L in product(combinations(A,P[a][1]),combinations(B,P[b][1])):
  H,L=set(H),set(L);m=H|L
  if m&F[1]!=H or m&F[2]!=L:continue
  if not pair(a,b,len(m&F[1]&F[2])):continue
  M=sum(1<<i for i in m)
  if not any(target(d,(x&M).bit_count()) for x,d in CY):yield G,F,M
import sys,json
mark_type=sys.argv[1]
E=json.load(open('x0-rim-triples.json'))
big='BCJONMX'
raw=open('x0_lower_focus_pq.log').read().splitlines()
FIVE={p:{w[:5] for w in raw if len(w)>6 and w[2]==p and w[5]==' ' and w[6].isdigit()} for p in 'PQ'}
assert {p:len(S) for p,S in FIVE.items()}=={'P':82,'Q':88}
for p in FIVE:FIVE[p]|={w[::-1] for w in FIVE[p]}
priority='COMJQPH'
exclude=priority[:priority.index(mark_type)]
labels=''.join(x for x in big+'PQH' if x not in exclude)
def valid5(w):return len(w)<5 or w[-3] not in FIVE or w[-5:] in FIVE[w[-3]]
FPROJ={}
for p,vals in FIVE.items():
 for mask in range(32):
  FPROJ[p,mask]={''.join(w[i] for i in range(5) if mask>>i&1) for w in vals}
def partial5(w):
 n=len(w)
 for i,x in enumerate(w):
  if x not in FIVE:continue
  pos=[(i+j)%10 for j in range(-2,3)]
  mask=sum(1<<k for k,a in enumerate(pos) if a<n)
  v=''.join(w[a] for a in pos if a<n)
  if v not in FPROJ[x,mask]:return False
 return True
K=defaultdict(Counter); S=Counter()
def walk(G,F,M,last,prev,w):
 i=len(w)
 if i==10:
  if w[-2:]+w[0] not in E or w[-1]+w[:2] not in E:return
  if any(not valid5((w+w)[i:i+5]) for i in range(10)):return
  if 'X'*7 in w+w:return
  if len(F[last]&F[1])==2:S[w]+=1
  return
 p,=(F[0]&F[last])-F[prev]
 if any(p in g for j,g in F.items() if j not in (0,last)):return
 for x in labels:
  if w[-2:]+x not in E or (x=='X' and w.count('X')==7):continue
  if sum(z in 'PQH' for z in w+x)>3 or (w+x).count('P')>1:continue
  if not partial5(w+x) or (w+x).count('J')>2:continue
  if w.endswith('X'*6) and x=='X':continue
  z=len(F)
  def next(G,F,M,E):
   W=w+x
   js=[j+1 for j,a in enumerate(W) if a=='J']
   if len(js)==2:
    if any(all(len(F[k+1]&F[q])!=2 for q in js) for k,a in enumerate(W) if a in 'NX'):
     return
   walk(G,F,M,z,last,W)
  extend(G,F,M,*P[x],(0,last),tuple(j for j in F if j not in (0,last)),p,K[i],next)
for b in (sys.argv[2:] or labels):
 if not partial5(mark_type+b):continue
 for G,F,M in base(mark_type,b):walk(G,F,M,2,1,mark_type+b)
 print('PREFIX',mark_type+b,dict(K),sum(S.values()),flush=True)
print('FINAL',mark_type,dict(K),sum(S.values()),S,flush=True)
assert mark_type=='J' and sys.argv[2:]==list('BJ NXPQ'.replace(' ',''))
assert not S and K[6]['extension','tested']==65153 and not K[6]['extension','survive']
