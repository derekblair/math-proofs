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
exclude=priority[:priority.index('M')]
labels=''.join(x for x in big+'PQH' if x not in exclude)
def valid5(w):return len(w)<5 or w[-3] not in FIVE or w[-5:] in FIVE[w[-3]]
K=defaultdict(Counter); S=Counter()
def walk(G,F,M,last,prev,w,force):
 i=len(w)
 if i==10:
  if w[-2:]+w[0] not in E or w[-1]+w[:2] not in E:return
  if any(not valid5((w+w)[i:i+5]) for i in range(10)):return
  if 'X'*7 in w+w:return
  if len(F[last]&F[1])==2:S[w]+=1
  return
 p,=(F[0]&F[last])-F[prev]
 if any(p in g for j,g in F.items() if j not in (0,last)):return
 for x in (force[i:i+1] if i<len(force) else labels):
  if w[-2:]+x not in E or (x=='X' and w.count('X')==7):continue
  if sum(z in 'PQH' for z in w+x)>3 or (w+x).count('P')>1:continue
  if not valid5(w+x):continue
  if w.endswith('X'*6) and x=='X':continue
  z=len(F)
  extend(G,F,M,*P[x],(0,last),tuple(j for j in F if j not in (0,last)),p,K[i],
         lambda H,J,N,D:walk(H,J,N,z,last,w+x,force))
assert mark_type in 'PQ'
for word in sorted(FIVE[mark_type]):
 if 'M' not in (word[1],word[3]):continue
 if set(word)-set(labels) or word.count('P')>1:continue
 if word>word[::-1]:continue
 a,b=word[:2]
 for G,F,M in base(a,b):walk(G,F,M,2,1,word[:2],word)
 print('PREFIX',word,dict(K),sum(S.values()),flush=True)
print('FINAL',mark_type,dict(K),sum(S.values()),S,flush=True)
assert mark_type in 'PQ' and not S
assert K[5]['extension','tested']=={'P':354443,'Q':164915}[mark_type]
assert not K[5]['extension','survive']
