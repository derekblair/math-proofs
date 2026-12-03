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
W=json.loads(Path(__file__).with_name("charts.json").read_text())
assert all(len(w) in (4,8,16,32,64,128) for w in W)
D=[sets(w) for w in W]
def project(x,y,p):
 if p:
  x%=p;y%=p
  if x:return (1,y*pow(x,-1,p)%p)
  return (0,1)if y else (0,0)
 s=gcd(x,y)*(1 if x>0 or x==0 and y>0 else -1)
 return (x//s,y//s)
from fractions import Fraction
def check(p,D,m):
 S={}
 for x,y,z in D:
  if x==y==0:
   if p and z%p==0:return False
  else:
   d=project(x,y,p)
   if d==(0,0):return False
   r=project(x,y,None)
   k=x//r[0] if r[0] else y//r[1]
   S.setdefault(d,set()).add((r,Fraction(2*z-x*y,2*k)))
 return max(map(len,S.values()),default=0) if m is None else len(S.get(m,()))
ub=[]
for i,S in enumerate(D):
 B=2*max(abs(t)for x,y,z in S for t in (x,y))**2
 C=max((abs(z)for x,y,z in S if not(x or y)),default=0)
 ub.append(max(B,C,check(0,S,None)))
assert min(ub)<=18
for p in (11,13,17):
 for L in [(1,i)for i in range(p)]+[(0,1)]:
  assert any(type(q:=check(p,S,L)) is int and q<p for S in D)
 print(p,p+1,'projective directions checked')
print('all primes >18 covered by an integral chart; charts:',len(W))
