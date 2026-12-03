from itertools import product
import json
from pathlib import Path
def add_chord_tags(E,n):
 P=list(range(n));k=0
 def root(i):
  while P[i]!=i:i=P[i]
  return i
 R=[]
 for a,b,w in E:
  x,y=root(a),root(b)
  if x==y:j=k;k+=1
  else:j=-1;P[x]=y
  R.append((a,b,w,j))
 return R,k
def lift(E,v):
 return [(3*a+s,3*b+(s+(v[k]if k>=0 else 0))%3,w)for a,b,w,k in E for s in range(3)]
def find_cycles(E,n,balanced=False):
 E,k=add_chord_tags(E,n)
 G=[[]for _ in range(n)]
 for j,(a,b,w,z)in enumerate(E):
  G[a].append((b,j,w,z,1));G[b].append((a,j,w,z,-1))
 D=set();v=[0]*k
 def go(a,s,se,last,total,mask,count,h,k0):
  for u,i,w,z,d in G[a]:
   if i==last:continue
   length=total+w
   b=i//(len(E)//6)
   H,K=h+(b==4),k0+(b==5)
   if u==s:
    if count>=2 and i>se and length>=4 and length&(length-1)==0 and (not balanced or H==K):
     R=v[:]
     if z>=0:R[z]=(R[z]+d)%3
     x=next((a for a in R if a),0)
     D.add(tuple(x*a%3 for a in R))
   elif u>s and not(mask>>u&1):
    if z>=0:v[z]=(v[z]+d)%3
    go(u,s,se if se>=0 else i,i,length,mask|1<<u,count+1,H,K)
    if z>=0:v[z]=(v[z]-d)%3
 for s in range(n):go(s,s,-1,-1,0,1<<s,1,0,0)
 return D,k
def bm(v):
 m=(1,0,0);sz=1
 for a in v:
  m=tuple(m[j]|m[(j-a)%3]<<sz|m[(j-2*a)%3]<<(2*sz)for j in range(3));sz*=3
 return m[0]
R=json.loads(Path(__file__).with_name('charts.json').read_text())
W={(ell,tuple(v),tuple(w)):(L,Z) for ell,v,w,L,Z in R}
assert len(W)==len(R)==526
expected=set()
count={32:0,64:0}

def verify_cycle(E,n,L,W):
 assert L in (32,64) and len(W)>=2
 for s in E[W[0]][:2]:
  v=s;seen=set();length=0
  for i in W:
   a,b,w=E[i]
   if v in seen or v not in (a,b):break
   seen.add(v);v=b if v==a else a;length+=w
  else:
   if v==s and len(set(W))==len(W) and length==L:return True
 return False

for ell in (1,4):
 G,k=add_chord_tags([(0,1,4),(0,1,4),(2,3,4),(2,3,4),(0,2,ell),(1,3,8-ell)],4)
 assert k==3
 d,k=find_cycles([e[:3]for e in G],4,ell==1)
 cov=0
 for v in d:cov|=bm(v)
 assert cov.bit_count()==3**3
 for v in product(range(3),repeat=3):
  if next((x for x in v if x),0)!=1:continue
  E=lift(G,v);d,k=find_cycles(E,12,ell==1)
  assert k==7
  cov=0
  for u in d:cov|=bm(u)
  E1,k=add_chord_tags(E,12)
  for w in product(range(3),repeat=7):
   idx=sum(z*3**i for i,z in enumerate(w))
   if cov>>idx&1 or next((x for x in w if x),0)!=1:continue
   C=(ell,v,w);expected.add(C)
   L,Z=W[C];F=lift(E1,w)
   assert verify_cycle(F,36,L,Z)
   if ell==1:assert sum(i//9==4 for i in Z)==sum(i//9==5 for i in Z)
   count[L]+=1
assert expected=={q for q in W if q[0] in (1,4)}
print('all 26 normalized first-stage graphs (balanced or equal connector lengths) and',len(expected),'exceptional second-stage circuits verified;',count)
