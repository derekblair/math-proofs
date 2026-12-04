#!/usr/bin/env python3
"""Standard-library exact replay. Use --price to emit the complete integer local query."""
from fractions import Fraction as F
from math import comb
from itertools import permutations
from pathlib import Path
from fractions import Fraction
import json, sys, re
# The named predecessor files in the parent directory define literal face order.
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from four_face_glue_check import E3,E4,D4,faces,S4,G4,J3,J4,kind,keys
from edge_hist_glue import state_index,canonical,domains
here=Path(__file__).resolve().parent
w=json.loads((here/'ROOT-DUAL.json').read_text())
m=683;p=F(m,1024); k=110
D=[1024]+[512*comb(7,t) for t in range(1,8)]+[7168*comb(6,t) for t in range(7)]
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,t,j):return sum((-1)**a*C(j,a)*C(n-j,t-a) for a in range(t+1))
rows=[]
def blank():return [F(0)]*k
def row(a,l,h=None):
 rows.append((a,l,l if h is None else h))
a=blank();a[0]=1;row(a,683)
a=blank();a[15:107]=[1]*92;row(a,1792)
for j,v,d in zip(range(5),(0,1,2,8,9),[12,*map(len,J3)]):
 a=blank();a[v]=-F(d*1792,D[v]);a[15:107]=[x[j] for x in keys];row(a,0)
for j in range(8):
 a=blank()
 for t in range(8):a[t]=F(K(7,t,j),D[t])
 if j<7:
  b=blank()
  for t in range(7):b[8+t]=F(2*K(6,t,j),D[8+t])
  row([v-u for v,u in zip(a,b)],0,float('inf'))
  a=[v+(7-j)*u for v,u in zip(a,b)]
 if j==0:row(a,683*p)
 else:row(a,0,float('inf'))
a=blank();a[15:107]=[x[7] for x in keys];row(a,3420)
a=blank();a[8]=1;row(a,2990)
for j,i in [(5,107),(6,108)]:
 a=blank();a[15:107]=[x[j] for x in keys];a[i]=-6;row(a,0)
a=blank();a[107]=1;a[108]=-1;row(a,1)
a=blank();a[107]=1;row(a,6,float('inf'))
n=len(rows);assert n==28
for j in range(92):
 a=blank();a[15+j]=-5;row(a,0)
for j in (3,10):
 a=blank();a[j]=-1;row(a,0)
for j in range(5):
 a=blank();row(a,sum(q*C(d,j)*C(8-d,4-j) for d,q in [(5,170),(6,86)]))
a=blank();a[109]=-30;row(a,345)
S=state_index()
for _ in S:row(blank(),0)
lower=F(0); coeff=blank()
def use(i,t,j):
 global lower, coeff
 a,l,h=rows[i]
 assert (l==h if j==0 else j*t<=0)
 b=l if j<=0 else h
 assert b!=float('inf')
 lower+=t*b
 coeff=[x+t*y for x,y in zip(coeff,a)]
for i,t in w['equalities']:use(i,t,0)
for i,t in w['lower']:use(i,-t,-1)
for i,t in w['upper']:use(i,t,1)
Y=dict(w['equalities']); f=lambda j:Y.get(n+j,0)
weights=dict(zip(S,[f(100+i) for i in range(len(S))]))
beta=list(domains());assert len(beta)==208
upper_beta=1024*max(-sum(v*weights[t] for t,v in q.items()) for _,_,q in beta)
lc=[max(F(0),2*p-1)*a for a in D]+[0]*92
hc=[p*a for a in D]+[1792]*92
upper_small=sum(a*(h if a>0 else l) for a,l,h in zip(coeff,lc,hc))
z,o,u=coeff[-3:]
assert z+o<=0 # o = z_count - 1 and z_count >= 6
base_gap=lower-upper_small-6*z-5*o-upper_beta
assert base_gap==71169453 and u==20911590
if len(sys.argv)>1 and sys.argv[1]=='--price':
 print(*[f(j) for j in range(100)])
 print(*[kind.get(j,-1) for j in range(4096)])
 for a in faces:assert a==sorted(a);print(*a)
 for W in [S4,G4,*J4]:print(len(W),*W)
 D3={e:i for i,e in enumerate(E3)}
 for p in permutations(range(3)):
  for d in range(8):
   def v(x):return d ^ sum((x>>i&1)<<j for i,j in enumerate(p))
   print(*[D3[tuple(sorted((v(x),v(y))))] for x,y in E3])
 for x,y in E4:
  k=x^y;parts=[D4[x,y]]
  def pos(x,y):return D4[tuple(sorted((x,y)))]
  for j in (1,2,4,8):
   if j!=k:parts.extend((pos(x,x^j),pos(y,y^j),pos(x^j,y^j)))
  assert len(set(parts))==10
  bit=sorted(parts);ix={v:i for i,v in enumerate(bit)}
  print(sum(1<<p for p in bit))
  out=[]
  for a in range(1024):
   k=sum((a>>ix[p]&1)<<j for j,p in enumerate(parts))
   out.append(weights[canonical(k&1,[(k>>j)&7 for j in (1,4,7)])])
  print(*out)
else:
 assert len(sys.argv)==2
 log=Path(sys.argv[1]).read_text()
 assert 'marked 26135353; ordered layer pairs 179136' in log
 scores={int(a):int(b) for a,b in re.findall(r'^(\d+) max (-?\d+)$',log,re.M)}
 assert set(scores)==set(range(25))
 slope=F(1131570,17)
 assert all(a<=slope*e for e,a in scores.items())
 for i in (0,1,2):
  ub=u*i+slope*(345+30*i)
  assert base_gap>ub
  print('even squares',23+2*i,'exact separation margin (scale 10^6):',base_gap-ub)
