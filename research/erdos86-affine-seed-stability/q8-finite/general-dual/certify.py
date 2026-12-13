#!/usr/bin/env python3
"""Verify the general 683-edge, <=31-even-square separation using exact arithmetic."""
from fractions import Fraction as F
from math import comb
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from pathlib import Path
import json,sys,re
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from four_face_glue_check import E3,E4,D4,faces,S4,G4,J3,J4,kind,keys
from edge_hist_glue import canonical,state_index
cap=31; w=json.loads((here/'GLOBAL-DUAL.json').read_text())
S=state_index(); n=28; core=109; k=118
Cv=[735,534,333,177,66,0,0,105,345]
bv=[40,30,20,11,4,0,0,5,16]
def pen(d):return (d-5)*(d-6)//2
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,t,j):return sum((-1)**a*C(j,a)*C(n-j,t-a) for a in range(t+1))
def blank():return [F(0)]*k
def root_domain():
 for r in (0,1):
  for h in combinations_with_replacement(range(7 if r else 8),7):
   if r==0 and 7 not in h:continue
   if canonical(r,h)!=(r,h):continue
   a=r+sum(t&1 for t in h); b=r+sum(t>>1&1 for t in h)
   if not a or not b:continue
   if r and ((a==1 and h!=(6,)*7) or (b==1 and h!=(5,)*7)):continue
   d=Counter(canonical(r,(h[i] for i in t)) for t in combinations(range(7),3))
   yield (r,h,d,a,b)
m=683;p=F(m,1024)
D=[1024]+[512*comb(7,t) for t in range(1,8)]+[7168*comb(6,t) for t in range(7)]
rows=[]
def row(a,l,h=None):rows.append((a,l,l if h is None else h))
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
a=blank();a[15:107]=[x[7] for x in keys]
for d in range(1,9):a[core+d]=-C(d,3)
row(a,0)
a=blank();a[8]=1
for d in range(1,9):a[core+d]=-C(d,2)
row(a,0)
for j,i in [(5,107),(6,108)]:
 a=blank();a[15:107]=[x[j] for x in keys];a[i]=-6;row(a,0)
a=blank();a[107]=1;a[108]=-1
for d in range(1,9):a[core+d]=-pen(d)
row(a,1)
a=blank();a[107]=1;row(a,6,float('inf'))
assert len(rows)==n
for j in range(92):
 a=blank();a[15+j]=-5;row(a,0)
for j in (3,10):
 a=blank();a[j]=-1;row(a,0)
for j in range(5):
 a=blank()
 for d in range(1,9):a[core+d]=-C(d,j)*C(8-d,4-j)
 row(a,0)
a=blank();a[core]=-30;row(a,345)
for exp,total in [(0,256),(1,1366)]:
 a=blank()
 for d in range(1,9):a[core+d]=d**exp
 row(a,total)
for cost,total in [(Cv,2298),(bv,164)]:
 a=blank()
 for d in range(1,9):a[core+d]=cost[d]
 row(a,-float('inf'),total)
for d in range(1,9):
 for z in (8,d):
  a=blank();a[core+d]=-z;row(a,0)
assert len(rows)==n+120
for _ in S:row(blank(),0)
Y=dict(w['equalities'])
righthand=F(0);coef=blank()
def use(i,j,t):
 global righthand,coef
 a,l,h=rows[i]
 if j==0:assert l==h
 else:assert j*t<=0
 v=l if j<=0 else h
 assert v not in (float('inf'),-float('inf'))
 coef=[x+t*y for x,y in zip(coef,a)]
 righthand+=v*t
for i,t in Y.items():use(i,0,t)
for i,t in w['lower']:use(i,-1,-t)
for i,t in w['upper']:use(i,1,t)
lp=[max(F(0),2*p-1)*a for a in D];hp=[p*a for a in D]
upper_pair=sum(c*(h if c>0 else l) for c,l,h in zip(coef[:15],lp,hp))
upper_q3=1792*max(coef[15:107])
def profiles():
 inds=[1,2,3,4,7,8];p=[0]*9
 def go(i,X,Y):
  if i==6:
   p[6]=43-sum((j-5)*p[j] for j in inds)
   p[5]=128-p[6]-sum(p[j] for j in inds)
   if min(p[5:7])>=0:yield tuple(p)
  else:
   j=inds[i]
   for c in range(min(X//Cv[j],Y//bv[j])+1):
    p[j]=c
    yield from go(i+1,X-c*Cv[j],Y-c*bv[j])
 yield from go(0,1149,82)
z,o=coef[107:109]
bucket={}
P=list(profiles());assert len(P)==len(set(P))==783
for pr in P:
 assert sum(pr)==128 and sum(d*pr[d] for d in range(9))==683
 v=sum(pr[d]*pen(d) for d in range(1,9))
 x=sum(pr[d]*coef[core+d] for d in range(1,9))
 bucket[v]=max(x,bucket.get(v,x))
upper_dn=max(x+y+(z+o)*(cap if z+o>0 else max(6,1+j+k))-o*(1+j+k)
             for j,x in bucket.items() for k,y in bucket.items() if 1+j+k<=cap)
uc=coef[core]
assert uc>=0
upper_u=uc*((cap-23)//2)
def f(i):return Y.get(n+i,0)
W={t:f(120+i) for i,t in enumerate(S)}
B=list(root_domain());assert len(B)==1751
bmax=[max(sum(-W[t]*v for t,v in q.items())+
          sum(f(104+2*(j-1))+r*f(105+2*(j-1)) for j in (a,b))
          for r_,h,q,a,b in B if r_==r) for r in (0,1)]
upper_b=341*bmax[0]+683*bmax[1]
left=righthand-upper_pair-upper_q3-upper_dn-upper_u-upper_b
assert left==2699749
if len(sys.argv)>1 and sys.argv[1]=='--price':
 print(*[f(j) for j in range(100)])
 print(*[kind.get(j,-1) for j in range(4096)])
 for a in faces:assert a==sorted(a);print(*a)
 for group in [S4,G4,*J4]:print(len(group),*group)
 D3={e:i for i,e in enumerate(E3)}
 for pi in permutations(range(3)):
  for d in range(8):
   def v(x):return d ^ sum((x>>i&1)<<j for i,j in enumerate(pi))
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
   out.append(W[canonical(k&1,[(k>>j)&7 for j in (1,4,7)])])
  print(*out)
else:
 assert len(sys.argv)==2
 log=Path(sys.argv[1]).read_text()
 assert 'marked 26135353; ordered layer pairs 179136; scored 26135353' in log
 scores={int(a):int(b) for a,b in re.findall(r'^(\d+) max (-?\d+)$',log,re.M)}
 assert set(scores)==set(range(25))
 assert all(v<=6 for e,v in scores.items() if e<16)
 assert max(scores.values())==335374
 # With k chosen 16-subsets from high-score Q4s, their pairwise
 # intersections are at most six elements. Cauchy on <=31 squares
 # gives (256-6*31) k <= 10*31 when k>0.
 assert 256-6*cap>0
 kmax=10*cap//(256-6*cap)
 assert kmax==4
 upper=1120*6+kmax*max(scores.values())
 margin=left-upper
 assert margin==1351533>0
 print('degree profiles',len(P),'ambient edge roots',len(B),'exact remaining target',left)
 print('high-score four-faces <=',kmax,'all four-faces upper',upper,'strict separation margin',margin)
