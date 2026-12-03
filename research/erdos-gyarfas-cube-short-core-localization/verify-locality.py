from itertools import combinations,product
from pathlib import Path
from collections import defaultdict,Counter
from sympy import Matrix,ZZ, Poly, Symbol, expand
from functools import lru_cache
from sympy.matrices.normalforms import smith_normal_form
import json
N=8
E=[(a,a^ (1<<j))for a in range(N)for j in range(3)if a<a^(1<<j)]
T=((0,1),(0,2),(0,4),(1,3),(1,5),(2,6),(3,7))
# All non-tree oriented gains are generators 1 through 5.
K={a:i+1 for i,a in enumerate(e for e in E if e not in T)}
for (a,b),i in list(K.items()):K[b,a]=-i
def reduce_word(L):
 U=[]
 for x in L:
  if x==0:continue
  if U and U[-1]==-x:U.pop()
  else:U.append(x)
 return tuple(U)
def inv(w):return tuple(-x for x in w[::-1])
def tree_frame(B):
 A=[[]for _ in range(8)]
 for a,b in B:A[a].append(b);A[b].append(a)
 W={0:()};Q=[0]
 for a in Q:
  for b in A[a]:
   if b not in W:
    W[b]=reduce_word(W[a]+(K.get((a,b),0),));Q.append(b)
 if len(W)!=8:return None
 return {e:reduce_word(W[e[0]]+(K.get(e,0),)+inv(W[e[1]]))for e in E if e not in B}
def shape(B,P):
 A={a:set()for a in range(8)}
 for a,b in B+P:A[a].add(b);A[b].add(a)
 Q=[a for a in A if len(A[a])==1]
 for a in Q:
  for b in tuple(A[a]):
   A[a].remove(b);A[b].remove(a)
   if len(A[b])==1:Q.append(b)
 roots=[v for v in A if len(A[v])==3]
 assert len(roots)==2
 u,v=roots
 paths=[]
 V=set()
 for x in sorted(A[u]):
  edge=tuple(sorted((u,x)))
  if edge in V:continue
  W=[u,x]
  while W[-1] not in roots:
   W.append(next(a for a in A[W[-1]] if a!=W[-2]))
  V.update(tuple(sorted(e))for e in zip(W,W[1:]))
  paths.append(W)
 if len(paths)==3 and all(w[-1]==v for w in paths):
  a=tuple(sorted(len(w)-1 for w in paths))
  short=[tuple(sorted(w))for w in paths if len(w)==2]
  return ('T',a),all(e in B for e in short)
 if len(paths)==2 and any(w[-1]==u for w in paths):
  x=next(w for w in paths if w[-1]==u);y=next(w for w in paths if w[-1]==v)
  used=y[-2];a=next(a for a in A[v]if a!=used)
  z=[v,a]
  while z[-1]!=v:z.append(next(b for b in A[z[-1]] if b!=z[-2]))
  return ('B',(len(y)-1,*sorted([len(x)-1,len(z)-1]))),True
 raise ValueError(paths)
C=set();short=set();theta=set();shapes=Counter()
for B in combinations(E,7):
 F=tree_frame(B)
 if F is None:continue
 for P in combinations(F,2):
  s,canonical=shape(B,P)
  shapes[s]+=1
  if canonical and s in [('T',(1,3,3)),('T',(1,3,5)),('B',(1,4,4))]:
   q=tuple(min(w,inv(w))for w in [F[k] for k in P])
   C.add(q)
   if s!=('T',(1,3,5)):short.add(q)
   if s==('T',(1,3,3)):theta.add(q)
print('shapes',shapes)
assert len(C)==143 and len(short)==80
print('143 local pairs including 80 short pairs')
R=set()
def winding(w):
 return tuple(w.count(i)-w.count(-i)for i in range(1,6))
for x,y in short:
 a,b=winding(x),winding(y)
 R.add(tuple(a[i]*b[j]-a[j]*b[i]for i,j in combinations(range(5),2)))
S=Matrix(sorted(R));D=smith_normal_form(S,domain=ZZ)
assert S.rank()==10 and all(abs(D[i,i])==1 for i in range(10))
print('exterior rank ten for short cores, all unit invariants')
z=(0,)*5
one=(1,z,z)
def add(a,b,s=1):return tuple(x+s*y for x,y in zip(a,b))
def times(A,B):
 a,x,y=A;b,u,v=B
 return a*b,add(x,u,a),add(y,v)
def evaluate(w,V,s):
 q=one
 for j in w:
  i=abs(j)-1
  a,x,y=V[i]
  if j<0:x=tuple(-a*u for u in x);y=tuple(-u for u in y)
  q=times(q,(a,x,y))
 return q
report=[]
for signs in product((1,-1),repeat=5):
 if -1 not in signs:continue
 c=signs.index(-1)
 V=[]
 for i,v in enumerate(signs):
  e=tuple(int(i==j)for j in range(5));V.append((v,z if i==c else e,e))
 U={w:evaluate(w,V,signs)for P in C for w in P}
 F=set()
 for a,b in C:
  x,y=U[a],U[b]
  if x[0]==y[0]==1:continue
  if x[0]==1:x,y=y,x
  w=y[1] if y[0]==1 else add(y[1],x[1],-1)
  for l in (x[2],y[2]):
   v=tuple(e*w[j]for e in l for j in range(5)if j!=c)
   if any(v):F.add(v)
 Q=Matrix(sorted(F))
 D=smith_normal_form(Q,domain=ZZ)
 failed=[abs(D[i,i])for i in range(min(D.shape)) if abs(D[i,i])!=1]
 report.append(dict(sign=signs,rank=Q.rank(),bad=list(map(int,failed))))

assert len(report)==31 and all(x['rank']==20 and all(f==2 for f in x['bad']) for x in report)
print('all 31 sign-shear pairing systems have full rank at odd primes')

def commRow(a,b,s,c):
 def phase(w):
  t=1;v=[0]*5
  for j in w:
   i=abs(j)-1
   if i!=c:v[i]+=t*(1 if j>0 else -s[i])
   t*=s[i]
  return t,v
 x,u=phase(a);y,w=phase(b)
 return tuple(((1-y)*a-(1-x)*b)//2 for i,(a,b) in enumerate(zip(u,w))if i!=c)
for signs in product((1,-1),repeat=5):
 if -1 not in signs:continue
 c=signs.index(-1)
 D=smith_normal_form(Matrix([commRow(a,b,signs,c)for a,b in theta]),domain=ZZ)
 assert all(abs(D[i,i])==1 for i in range(4))
print('all 31 dihedral systems exposed on T133 alone, odd characteristic')

def inPairs(a,b):
 return any(tuple(min(w,inv(w))for w in S) in short for S in [(a,b),(b,a)])
L=[[(4,), (3,), (2,), (5,-4,-2,3)], [(4,), (3,), (1,), (-2,3,5,-4)],
   [(4,), (2,), (1,), (1,-5)], [(3,), (2,), (1,), (-2,3,5,-4)]]
# Exact original surviving words as opposed to equivalent translations.
L[0][-1]=(-5,-3,2,4)
for i,words in enumerate(L,1):
 K={i}
 for w in words:
  assert inPairs((i,),w)
  U=[abs(j)for j in w if abs(j)not in K]
  assert len(U)==1;K.add(U[0])
 assert len(K)==5
print('every active first-four rotation is exposed')

r=Symbol('r')
data=json.loads(Path(__file__).with_name('rotations.json').read_text())
seen=set()
for a in data:
 s=tuple(a['signs']);assert s not in seen;seen.add(s)
 @lru_cache(None)
 def phase(w):
  t=1;v=[0]*4
  for j in w:
   i=abs(j)-1
   if i==4:t*=r if j>0 else r**-1
   else:v[i]+=t*(1 if j>0 else -s[i]);t*=s[i]
  return t,v
 def exp(w):return w.count(5)-w.count(-5)
 R=[]
 for u,v,k in a['pairs']:
  u,v=tuple(u),tuple(v)
  assert inPairs(u,v) and (abs(exp(u))==1 or abs(exp(v))==1)
  x,A=phase(u);y,B=phase(v)
  R.append([expand(((1-y)*a-(1-x)*b)*r**(-k))for a,b in zip(A,B)])
 assert len(R)==4
 P=Poly(expand(Matrix(R).det(method='berkowitz')),r)
 assert not P.is_zero
 c,P=P.primitive()
 assert abs(c)&(abs(c)-1)==0
 for h in (r,r-1,r+1):
  q=Poly(h,r)
  while P.degree()>0:
   t,z=P.div(q)
   if not z.is_zero:break
   P=t
 assert P.degree()==0
assert seen==set(product((1,-1),repeat=4))
print('all 16 sole-fifth-rotation cases exposed, odd characteristic')
