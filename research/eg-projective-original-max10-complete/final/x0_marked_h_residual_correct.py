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
import json,sys
E=json.load(open('x0-rim-triples.json'))
Q0=open('x0_lower_focus_pq.log').read().splitlines()
F={p:{s[:5] for s in Q0 if len(s)>6 and s[2]==p and s[5]==' ' and s[6].isdigit()} for p in 'PQ'}
assert {p:len(v) for p,v in F.items()}=={'P':82,'Q':88}
for p in F:F[p]|={w[::-1] for w in F[p]}
L=sys.argv[1]
assert L in 'MJ'
labels='BNXPQH'+('MJ' if L=='M' else 'J')
W=[]
def word(w):
 n=len(w)
 if w.count('X')>7 or 'X'*7 in w or sum(x in 'PQH' for x in w)>3 or w.count('P')>1 or w.count(L)>2 or w.count('J')>2:return
 if n==10:
  if w[-2:]+w[0] not in E or w[-1]+w[:2] not in E or 'X'*7 in w+w:return
  if any(''.join(w[(i+j)%10] for j in range(-2,3)) not in F[c] for i,c in enumerate(w) if c in F):return
  if any(w[i-1]!='H' or w[(i+1)%10]!='H' for i,c in enumerate(w) if c==L):return
  rots=[v[i:]+v[:i] for v in (w,w[::-1]) for i in range(10) if v[(i+1)%10]==L]
  if w==min(rots):W.append(w)
  return
 for x in labels:
  if w[-2:]+x not in E:continue
  if w[-1]==L and x!='H':continue
  if x==L and w[-1]!='H':continue
  word(w+x)
if 'H'+L+'H' in E:word('H'+L+'H')
print('WORDS',L,len(W),Counter(10-sum(c in 'PQH' for c in w) for w in W),flush=True)
R={}
for w in W:
 a=R
 for c in w[2:]:a=a.setdefault(c,{})
 a['END']=w
K=defaultdict(Counter);S=Counter()
def go(G,F,M,p,l,a,i):
 if 'END' in a:
  if len(F[l]&F[1])==2:S[a['END']]+=1
  return
 u,=(F[0]&F[l])-F[p]
 if any(u in T for j,T in F.items() if j not in (0,l)):return
 for x,z in a.items():
  nxt=len(F)
  extend(G,F,M,*P[x],(0,l),tuple(j for j in F if j not in (0,l)),u,K[i],
        lambda A,B,C,_:go(A,B,C,l,nxt,z,i+1))
for G,F,M in base('H',L):go(G,F,M,1,2,R,2)
print('FINAL',L,dict(K),sum(S.values()),S,flush=True)
assert not S and len(W)=={'M':8239,'J':2814}[L]
p={'M':6,'J':5}[L]
assert K[p]['extension','tested']=={'M':73040,'J':471475}[L]
assert not K[p]['extension','survive']
