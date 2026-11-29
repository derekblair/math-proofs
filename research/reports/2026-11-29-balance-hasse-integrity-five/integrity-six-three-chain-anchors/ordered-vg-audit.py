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
R=Random(112)
def vg(D):
 U=P.upside(D)
 def chain(M):return all(not M&~(D[i]|U[i]|(1<<i)) for i in P.bits(M))
 nonchain=False
 for i,j in combinations(range(len(D)),2):
  if (D[i]|U[i])>>j&1:continue
  nonchain=True
  if D[i]==D[j] and chain(U[i]&~U[j]) and chain(U[j]&~U[i]):return 1
  if U[i]==U[j] and chain(D[i]&~D[j]) and chain(D[j]&~D[i]):return 1
 return 0 if nonchain else 2
A=[tuple(sorted(R.sample(range(n),R.randint(0,10)))) for _ in range(6000)]
A += [tuple(map(int,l.split())) for l in open('large-resid-5.txt')]
P0=run(['./ordered-vg-audit'],input=''.join(str(len(a))+' '+' '.join(map(str,a))+'\n' for a in A),capture_output=True,text=True,check=True)
hist={}
for a,l in zip(A,P0.stdout.splitlines(),strict=True):
 d=[0,1,3]
 for i in a:d=join(d,T[i])
 v=vg(d);assert int(l)==v,(a,d,v)
 hist[v]=hist.get(v,0)+1
print('independent literal transitive closure versus bit aggregate',len(A),'profiles:',hist)
