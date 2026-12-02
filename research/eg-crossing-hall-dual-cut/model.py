from stars import STAR_TYPES
from allstars import TYPE
assert set(TYPE[0]) == set(STAR_TYPES)
from adj import adj
from collections import Counter
from fractions import Fraction
from itertools import product
from functools import lru_cache

P=(4,8,16,32)
@lru_cache(None)
def anyadj(A,B):
 d,u,m,s,k=A; e,v,n,t,l=B
 for U in range(3):
  for M in range(3-U):
   S=2-U-M
   if U>min(u,v) or M>min(m,n) or S>min(s,t):continue
   for f,g in product(range(S+1),repeat=2):
    if f+g>S or not(f<=k<=f+s-S and g<=l<=g+t-S):continue
    z=d+e-2; V=m+n-M; W=s+t-S; K=k+l+S-2*(f+g)
    if not any(z+V+2*W+K<=x<=z+2*V+6*W for x in P):return True
 return False
def families(C):
 A=[x for x in C if x[0]<=8 and not anyadj(x,x)]
 G={x:set() for x in A}
 for i,x in enumerate(A):
  for y in A[i+1:]:
   if not anyadj(x,y):G[x].add(y);G[y].add(x)
 def BK(R,P,X):
  if not P and not X:
   yield frozenset(R);return
  pivot=max(sorted(P|X),key=lambda v:len(P&G[v]))
  for v in sorted(P-G[pivot]):
   yield from BK(R|{v},P&G[v],X&G[v])
   P.remove(v);X.add(v)
 return list(BK(set(),set(A),set()))
def faces(D):
 C=[]
 for d in range(3,D+1):
  for u in range(d+1):
   for s in range(d-u+1):
    m=d-u-s
    if d==3 and s==0:continue
    for k in range(s+1):
     if not any(d+m+2*s+k<=a<=d+2*m+6*s for a in P):C.append((d,u,m,s,k))
 return C
@lru_cache(None)
def monoadj(A,B,colour):
 d,u,m,s,k=A; e,v,n,t,l=B
 ab=[u,m,s];bb=[v,n,t];X=2 if colour==0 else 0;M=2 if colour==1 else 0;S=2 if colour==2 else 0
 if min(ab[colour],bb[colour])<2:return False
 for f,g in product(range(S+1),repeat=2):
  if f+g>S or not(f<=k<=f+s-S and g<=l<=g+t-S):continue
  z=d+e-2;V=m+n-M;W=s+t-S;K=k+l+S-2*(f+g)
  if not any(z+V+2*W+K<=x<=z+2*V+6*W for x in P):return True
 return False
def monofamilies(C,i):
 A=[x for x in C if x[0]<=8 and 2*x[1+i]>x[0] and not monoadj(x,x,i)]
 G={x:set() for x in A}
 for j,x in enumerate(A):
  for y in A[j+1:]:
   if not monoadj(x,y,i):G[x].add(y);G[y].add(x)
 def BK(R,Q,X):
  if not Q and not X:
   yield frozenset(R);return
  pivot=max(sorted(Q|X),key=lambda v:len(Q&G[v]))
  for v in sorted(Q-G[pivot]):
   yield from BK(R|{v},Q&G[v],X&G[v])
   Q.remove(v);X.add(v)
 return list(BK(set(),set(A),set())) if A else []
def mono_row(F,i,XX):
 NN={x for x in F if x not in XX and any(monoadj(f,x,i) for f in XX)}
 def f(*x):
  if x in XX:return 2*x[1+i]-x[0]
  if x in NN:
   c=x[1+i]
   return -c if c==x[0] else 1-c 
  return 0
 return f

@lru_cache(None)
def cutadj(A,B,i):
 d,u,m,s,k=A;e,v,n,t,l=B
 for j in range(3):
  if j==i:continue
  U=int(0 in (i,j));M=int(1 in (i,j));S=int(2 in (i,j))
  if U>min(u,v) or M>min(m,n) or S>min(s,t):continue
  for f,g in product(range(S+1),repeat=2):
   if f+g>S or not(f<=k<=f+s-S and g<=l<=g+t-S):continue
   z=d+e-2;V=m+n-M;W=s+t-S;K=k+l+S-2*(f+g)
   if not any(z+V+2*W+K<=x<=z+2*V+6*W for x in P):return True
 return False
def cutfamilies(F,i):
 A=[x for x in F if x[0]<=8 and 0<x[i+1]<x[0] and not cutadj(x,x,i)]
 G={x:{y for y in A if y!=x and not cutadj(x,y,i)} for x in A}
 def BK(R,Q,X):
  if not Q and not X:
   yield frozenset(R);return
  pivot=max(sorted(Q|X),key=lambda v:len(Q&G[v]))
  for v in sorted(Q-G[pivot]):
   yield from BK(R|{v},Q&G[v],X&G[v])
   Q.remove(v);X.add(v)
 return list(BK(set(),set(A),set())) if A else []
def cut_row(F,i,XX):
 NN={x for x in F if x not in XX and any(cutadj(f,x,i) for f in XX)}
 return lambda *x:2 if x in XX else -2*min(x[1+i],x[0]-x[1+i]) if x in NN else 0

def build(D,objective,exact_chi=False,style='all'):
 F=faces(D);V=TYPE;Y=[(z,Counter(q)) for z,l in enumerate(V) for q in l]
 labels=[('f',x) for x in F]+[('y',z,tuple(sorted(Yi.items()))) for z,Yi in Y]+[('tail',x) for x in ('x','u','m','s','k')]+[('chi','nonnegative')]
 C=[];D0=[];A=[];B=[]
 def add(z,v,ineq=False,S=(),T=(),chi=0):
  row=[z(*f) for f in F]+[S(y) if S else 0 for y in Y]+list(T or [0]*5)+[chi]
  if ineq:C.append(row);D0.append(v)
  else:A.append(row);B.append(v)
 add(lambda d,u,m,s,k:u,3,T=(0,1,0,0,0))
 add(lambda d,u,m,s,k:6-d,0,T=(6,-1,-1,-1,0),chi=-6)
 add(lambda d,u,m,s,k:s-3*k,0,T=(0,0,0,1,-3))
 add(lambda *x:0,1,S=lambda Y: Y[0]==0)
 for z in range(3):
  for x in F:
   if x[1+z] and x[0]<=8:add(lambda *v:x[1+z] if x==v else 0,0,S=lambda Y:-Y[1][x] if Y[0]==z else 0)
  T=[0]*5;T[1+z]=1
  add(lambda *v:v[1+z] if v[0]>=9 else 0,0,S=lambda Y:-Y[1][(0,0,0,0,0)] if Y[0]==z else 0,T=T)
 add(lambda *x:0,0,True,T=(D+1,-1,-1,-1,0))
 add(lambda *x:0,0,True,T=(0,0,0,-1,1))
 if exact_chi:add(lambda *x:0,0,chi=1)
 A0=[f for f in F if f[1]==0 and f[0]<=8]
 O=[f for f in F if f not in A0]
 Q={x:sum(1<<i for i,a in enumerate(A0) if adj(a,x)) for x in O}
 for mask in range(1,1<<len(A0)):
  XX={x for i,x in enumerate(A0) if mask>>i&1}
  def fn(*x):return x[0] if x in XX else -((x[0]-x[1])//2) if x in Q and Q[x]&mask else 0
  add(fn,0,True,T=(0,0,-Fraction(1,2),-Fraction(1,2),0))
 for XX in families(F):
  add(lambda d,u,m,s,k:2*d if (d,u,m,s,k) in XX else -d,0,True,T=(0,-1,-1,-1,0))
 for XX in families(F):
  NN={x for x in F if x not in XX and any(anyadj(f,x) for f in XX)}
  add(lambda d,u,m,s,k:d if (d,u,m,s,k) in XX else -(d//2) if (d,u,m,s,k) in NN else 0,
      0,True,T=(0,-Fraction(1,2),-Fraction(1,2),-Fraction(1,2),0))
 for i in range(3):
  for XX in monofamilies(F,i):
   tail=tuple(-int(j==i+1) for j in range(5))
   add(mono_row(F,i,XX),0,True,T=tail)
 add(lambda d,u,m,s,k:(u if not s else 3 if d==3 else 0),3,True)
 for i in range(3):
  for XX in cutfamilies(F,i):
   tail=tuple(-2*int(j==i+1) for j in range(5))
   add(cut_row(F,i,XX),0,True,T=tail)
 if objective=='T':
  w=[-x[3] for x in F]+[0]*len(Y)+[0,0,0,-1,0]+[0]
 else:
  w=[-x[0] for x in F]+[0]*len(Y)+[0,-1,-1,-1,0]+[0]
 return F,Y,labels,A,B,C,D0,w
