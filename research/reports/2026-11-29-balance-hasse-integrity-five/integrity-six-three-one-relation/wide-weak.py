from pair3 import join
from gen3 import fibres,P
from math import comb
from functools import cache
from collections import Counter
from itertools import combinations,permutations
import sys
cfg=int(sys.argv[1]) if len(sys.argv)>1 else 2
r=open(f'major{cfg}');n,m=map(int,next(r).split())
T=[tuple(map(int,next(r).split()[1:])) for _ in range(n)]
O=tuple(permutations(range(3)))
M=(0,2,1) if cfg==2 else (0,1,2)
@cache
def norm(D):
 F=[Counter() for _ in O]
 for pos,w in fibres(tuple(D)).items():
  h=tuple(sorted(range(3),key=pos.__getitem__))
  a,b,c=(pos[i] for i in h)
  F[O.index(h)][a,b-a-1,c-b-1,len(D)-1-c]+=w
 return tuple(tuple(C.items()) for C in F)
@cache
def coef(a,b,c,d,e,f,g,h):
 return comb(a+e,e)*comb(b+f,f)*comb(c+g,g)*comb(d+h,h)
def conv(A,B):
 X=[]
 for U,V in zip(A,B):
  C=Counter()
  for (a,b,c,d),v in U:
   for (e,f,g,h),w in V:
    C[a+e,b+f,c+g,d+h]+=coef(a,b,c,d,e,f,g,h)*v*w
  X.append(tuple(C.items()))
 return tuple(X)
unit=((((0,0,0,0),1),),)*len(O)
def poly(A,E=None):
 R=unit
 for i in A:R=conv(R,norm(T[i]))
 return R if E is None else conv(R,norm(tuple(E)))
def total(F):return tuple(sum(v for _,v in C) for C in F)
def add(D,a,b):
 Q=list(D);Q[b]|=1<<a
 return Q
def test(A):
 V=total(poly(A));Z=sum(V)
 if not Z:raise AssertionError(A)
 for x,y in combinations(M,2):
  q=sum(v for h,v in zip(O,V) if h.index(x)<h.index(y))
  if Z<=3*q<=2*Z:return 'anchor'
  if 3*q<Z:return 'wrong-majority'
 for i,t in enumerate(A):
  D=T[t]
  for a,b in combinations(range(len(D)),2):
   if b<3 or D[a]>>b&1 or D[b]>>a&1:continue
   E=add(D,a,b)
   u=sum(total(poly(A[:i]+A[i+1:],E)))
   if Z<=3*u<=2*Z:return 'local'
 for i,j in combinations(range(len(A)),2):
  D,E=T[A[i]],T[A[j]]
  F=join(D,E)
  for a in range(3,len(D)):
   for b in range(len(D),len(F)):
    if F[a]>>b&1 or F[b]>>a&1:continue
    u=sum(total(poly(tuple(t for k,t in enumerate(A) if k not in (i,j)),add(F,a,b))))
    if Z<=3*u<=2*Z:return 'cross'
 return None
H=Counter()
for l in open(sys.argv[2] if len(sys.argv)>2 else f'wide{cfg}.txt'):
 N,A=l.split(':');A=tuple(map(int,A.split()))
 assert 3+sum(len(T[t])-3 for t in A)==int(N)
 R=test(A)
 assert R,(N,A)
 H[int(N),R]+=1
print('terminal wide Python unbounded integers',sum(H.values()),sorted(H.items()))
