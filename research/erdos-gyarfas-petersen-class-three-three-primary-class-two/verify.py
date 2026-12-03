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
assert all(len(w) in (4,8,16,32,64,128,256) for w in W)
D=[sets(w) for w in W]
from fractions import Fraction

def probe(m,L,D):
 count={}
 for x,y,z in D:
  if x%m==y%m==0:
   if x or y or z%m==0:return None
   continue
  if L and (x*L[1]-y*L[0])%m:continue
  if L is None and (x%3 or y%3):continue
  k=gcd(x,y)*(1 if x>0 or x==0 and y>0 else -1)
  if k%3: sig=(x//k,y//k,Fraction(2*z-x*y,2*k))
  else:sig=(x,y,z,'exact')
  count[sig]=gcd(m,k)
 return sum(count.values())
def dirs(m):
 return [None]+[(1,a)for a in range(m)]+[(3*b,1)for b in range(m//3)]
# Tail, all m=3^s≥27: no line merging or central vanishing.
T=D[0]; B=max(abs(q) for x,y,z in T for q in (x,y))
assert 2*B*B<=18
assert all(abs(z)<=4 for x,y,z in T if not(x or y))
lines={}
for x,y,z in T:
 if x or y:
  k=gcd(x,y)*(1 if x>0 or x==0 and y>0 else -1)
  assert k%3!=0
  a=(x//k,y//k)
  lines.setdefault(a,set()).add(Fraction(2*z-x*y,2*k))
assert max(map(len,lines.values()))<=12
# Finite order-nine cases, other than its exceptional anti-diagonal.
for L in dirs(9):
 if L!=(1,8):
  assert any((s:=probe(9,L,T))is not None and s<9 for T in D)
# Exceptional anti-diagonal: integral primitive direction (1,-1)
# and fewer than nine normalized central residues.
C=set()
for x,y,z in D[1]:
 if x==y==0:assert z%9!=0;continue
 assert x%9!=0 or y%9!=0
 if (x+y)%9==0:
  assert x+y==0 and x%3!=0
  C.add((2*z-x*y)*pow(2*x,-1,9)%9)
assert len(C)<9
print(len(D),'universal charts; all 13 order-nine stabilizer alternatives;',
      len(C),'exceptional offsets; integral bounds 18/4/12')
