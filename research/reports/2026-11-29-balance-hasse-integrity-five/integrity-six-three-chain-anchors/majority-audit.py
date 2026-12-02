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
from collections import defaultdict
from itertools import permutations
R=Random(97)
Q=[]
for _ in range(180):
 a,b=R.sample(T,2);d=join(a,b)
 if len(d)<=8:Q.append(d)
for l in open('mp.log'):
 if not l.startswith('triple') and len(Q)<120:
  i,j=map(int,l.split());d=join(T[i],T[j])
  if len(d)<=8:Q.append(d)
def reject(D):
 n=len(D);r=list(range(n))
 F=defaultdict(list)
 LL=[]
 for q in permutations(r):
  d=0
  for x in q:
   if D[x]&~d:break
   d|=1<<x
  else:
   p=tuple(q.index(x) for x in r)
   LL.append(p);F[p[:3]].append(p)
 key=list(F)
 E={}
 for i in r:
  for j in r:
   if i!=j and not(D[i]>>j&1 or D[j]>>i&1):
    E[i,j]=tuple(3*sum(pos[i]<pos[j] for pos in F[h])-2*len(F[h]) for h in key)
 @cache
 def ok(e,f):
  X,Y=E[e],E[f]
  if any(x>0 and y>0 for x,y in zip(X,Y)):return True
  A=[(x,-y) for x,y in zip(X,Y) if x>0]
  B=[(y,-x) for x,y in zip(X,Y) if y>0]
  return any(a*c>b*d for a,b in A for c,d in B)
 for p in LL:
  sel=[e for e in E if p[e[0]]<p[e[1]]]
  if all(max(E[e])>0 for e in sel) and all(ok(e,f) for e,f in combinations(sel,2)):return False
 return True
p=run(['./majority-audit'],input=''.join(str(len(d))+' '+' '.join(map(str,d))+'\n' for d in Q),text=True,capture_output=True,check=True)
c=0
for D,r in zip(Q,p.stdout.splitlines(),strict=True):
 a=reject(D);assert a==bool(int(r)),(D,a,r);c+=a
print('literal order and fibre majority audit',len(Q),'profiles,',c,'cut')
