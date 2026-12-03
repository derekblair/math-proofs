from pathlib import Path
from itertools import combinations
from math import gcd
from collections import Counter
import json

I=(0,1)+(0,)*14
arms=((0,2,1),(0,3,4,1),(0,5,6,1))
E={}
for j,U in enumerate(arms):
    for k,(a,b) in enumerate(zip(U,U[1:])):
        g=j if k==0 else 0
        E[a,b]=g;E[b,a]=-g

def step(x,g):
    if g==0:return x
    b=list(x)
    for j in range(2,len(x)):
        i=j
        sign=1
        while i>1 and (i&1)==abs(g)-1:
            i>>=1
            sign=1 if g>0 else -sign
            b[j]+=sign*x[i]
            if g>0:break
    return tuple(b)

def mul(a,b):return (a[0]+b[0],a[1]+b[1],a[2]+b[2]+a[0]*b[1])
def inv(a):return (-a[0],-a[1],-a[2]+a[0]*a[1])
def sets(W):
 P=I; Q=(0,0,0); prior=[];D=set()
 for a,b in zip(W,W[1:]+W[:1]):
  for c,v in prior:
   if a==c:
    d=mul(Q,inv(v));assert d!=(0,0,0)
    D.add(min(d,inv(d)))
  prior.append((a,Q))
  e=E[a,b]
  Q=mul(Q,((e==1)-(e==-1),(e==2)-(e==-2),0));P=step(P,e)
 assert P==I and Q==(0,0,0)
 return D
def project(x,y,p):
 if p:
  x%=p;y%=p
  if x:return (1,y*pow(x,-1,p)%p)
  return (0,1)if y else (0,0)
 s=gcd(x,y)*(1 if x>0 or x==0 and y>0 else -1)
 return (x//s,y//s)
R=json.loads(Path(__file__).with_name("charts.json").read_text())
seen=set()
for L,W in R:
 L=tuple(L);assert L not in seen;seen.add(L)
 assert len(W)==128
 S=set();C=set()
 for x,y,z in sets(W):
  if x==y==0:
   assert z%7!=0
   continue
  v=project(x,y,7)
  assert v!=(0,0)
  if v==L:
   u=project(x,y,None)
   k=x//u[0] if u[0] else y//u[1]
   S.add(u)
   C.add((2*z-x*y)*pow(2*k,-1,7)%7)
 assert len(S)<=1 and len(C)<7
 print(L,len(C),'forbidden offsets')
assert seen=={(1,j) for j in range(7)}|{(0,1)}
