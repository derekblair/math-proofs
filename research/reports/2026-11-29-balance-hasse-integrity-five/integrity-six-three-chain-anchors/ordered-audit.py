from gen3 import fibres,P
from pair3 import join
from functools import cache
from itertools import combinations
from collections import Counter
from math import comb
import sys
R=open('major5');n,m=map(int,next(R).split())
T=[tuple(map(int,next(R).split()[1:])) for _ in range(n)]
@cache
def part(D):
 return tuple(((a,b-a-1,c-b-1,len(D)-1-c),v) for (a,b,c),v in fibres(D).items())
@cache
def qq(a,b,c,d,e,f,g,h):
 return comb(a+e,e)*comb(b+f,f)*comb(c+g,g)*comb(d+h,h)
def conv(A,B):
 C=Counter()
 for (a,b,c,d),v in A:
  for (e,f,g,h),w in B:
   C[a+e,b+f,c+g,d+h]+=qq(a,b,c,d,e,f,g,h)*v*w
 return tuple(C.items())
def poly(A,B=None):
 C=(((0,0,0,0),1),)
 for i in A:C=conv(C,part(T[i]))
 if B is not None:C=conv(C,part(tuple(B)))
 return C
def total(A):return sum(v for m,v in A)
def ext(D,i,j):
 O=list(D);O[j]|=1<<i;return tuple(O)
def isbal(x,z):
 assert z>0 and 0<=x<=z
 return z<=3*x<=2*z
def check(A):
 Z=total(poly(A));L=len(A)
 def rest(*ix):return tuple(a for i,a in enumerate(A) if i not in ix)
 Q=[]
 for r,a in enumerate(A):
  D=T[a]
  for i in range(len(D)):
   for j in range(max(3,i+1),len(D)):
    if D[i]>>j&1 or D[j]>>i&1:continue
    O=ext(D,i,j);H=sum(z for _,z in part(O))/sum(z for _,z in part(D))
    Q.append((abs(.5-H),r,i,j,O))
 for _,r,i,j,O in sorted(Q):
  if isbal(total(poly(rest(r),O)),Z):return ('local',r,i,j)
 for r,s in combinations(range(L),2):
  D,E=T[A[r]],T[A[s]]
  J=join(D,E);U=P.upside(J)
  for i in range(3,len(D)):
   for j in range(len(D),len(J)):
    if (J[i]|U[i])>>j&1:continue
    if isbal(total(poly(rest(r,s),ext(J,i,j))),Z):return ('cross',r,s,i,j)
 return None
from random import Random
from subprocess import run
R=Random(891)
A=[tuple(sorted(R.sample(range(n),R.randint(1,8)))) for _ in range(60)]
big=[tuple(map(int,l.split())) for l in open('large-resid-5.txt')]
# That older archive covers n≥27, beyond this evaluator. For large input use
# their legal prefixes (still real compatibility cliques).
A += [a[:-2] for a in R.sample(big,60)]
A=[a for a in A if sum(len(T[i])-3 for i in a)<=23]
P0=run(['./ordered-audit'],input=''.join(str(len(a))+' '+' '.join(map(str,a))+'\n' for a in A),capture_output=True,text=True,check=True)
c=0
for a,l in zip(A,P0.stdout.splitlines(),strict=True):
 z,*events=l.split();s=sum(len(T[i])-3 for i in a);k=len(a);mult=6**k
 assert int(z)==mult*total(poly(a)),(a,s,k,z,mult*total(poly(a)))
 for pair in events:
  ij,v=pair.split(':');i,j,x,y=map(int,ij.split(','))
  if i==j:d=T[a[i]];sc=mult
  else:d=join(T[a[i]],T[a[j]]);sc=20*mult
  b=tuple(ix for h,ix in enumerate(a) if h!=i and h!=j)
  assert int(v)==sc*total(poly(b,ext(d,x,y))),(a,i,j,x,y)
  c+=1
print('independent Python literal binomial shuffles verified',len(A),'denominators and',c,'event numerators')
