from pathlib import Path
from itertools import product
from collections import Counter
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction
from math import lcm
p=Path(__file__).parent
with redirect_stdout(StringIO()):
 P=run_path(str(p/'rank-eight-d160-w13-no-nine-ten-residual.py'))
W=P['W']; residual=P['residual']
def matrix(s,minside):
 m=27-s;k=27-2*minside
 R=list(range((m-k+1)//2,m//2+1)); S=list(range((s-k+1)//2,s//2+1))
 pairs=[(q,j) for q,j in product(R,S) if (m-2*q)+(s-2*j)<=k]
 fold=lambda v:min(v,27-v)
 L=[(fold(q+j),fold(q+s-j)) for q,j in pairs]
 M=[[int(q==h) for q,j in pairs] for h in R]+[[int(j==h) for q,j in pairs] for h in S]
 M.extend([(x==h)+(y==h) for x,y in L] for h in range(minside,14))
 return m,R,S,pairs,M
def eliminate(M):
 V=len(M[0]); T=len(M)
 Q=[[Fraction(c) for c in row+[int(i==j) for j in range(T)]] for i,row in enumerate(M)]
 L=[]
 for c in range(V):
  f=next((j for j in range(len(L),T) if Q[j][c]),None)
  if f is None:continue
  r=len(L);L.append(c)
  Q[r],Q[f]=Q[f],Q[r]
  q=Q[r][c];Q[r]=[x/q for x in Q[r]]
  for j in range(T):
   if j!=r and (a:=Q[j][c]):Q[j]=[x-a*y for x,y in zip(Q[j],Q[r])]
 D=lcm(*(a.denominator for row in Q for a in row))
 C=[i for i in range(V) if i not in L]
 Q=[[int(a*D) for a in row] for row in Q]
 I=[tuple((j,a) for j,a in enumerate(row[V:]) if a) for row in Q]
 return L,C,D,Q,I
for s in (11,12,13):
 m,R,S,X,M=matrix(s,10);L,C,D,Q,I=eliminate(M)
 U=residual(m,7,R[0]);V=residual(s,7,S[0])
 print('side',s,'half counts',len(U),len(V),'rank',len(L),'nullity',len(C),'denom',D,flush=True)
def compatible(s,R,S,X,M,L,C,D,Q,I,rc,sc,f):
 t=rc+sc+tuple(f[h-9]-int(h==s) for h in range(10,14))
 b=[sum(a*t[j] for j,a in A) for A in I]
 if any(b[len(L):]):return
 caps=[min(rc[X[c][0]-R[0]],sc[X[c][1]-S[0]]) for c in C]
 for F in product(*(range(a+1) for a in caps)):
  O=[0]*len(X)
  for i,x in zip(C,F):O[i]=x
  for k,i in enumerate(L):
   a=b[k]-sum(Q[k][c]*O[c] for c in C)
   if a<0 or a%D:break
   O[i]=a//D
  else:
   assert all(sum(a*c for a,c in zip(U,O))==v for U,v in zip(M,t))
   yield O
from functools import lru_cache
K=P['K']
@lru_cache(None)
def linearA(E,n,z):
 if sum(k*c for k,c in enumerate(E))!=64*(n-z):return False
 U=[sum(c*K(n-z,j,w) for w,c in enumerate(E) if c) for j in range(n+1-z)]
 return all(t>=0 and t%128==0 for t in U) and U[1]==U[2]==0
ALL=set(W)
for s in (10,11,12,13):
 m,R,S,X,M=matrix(s,10);L,C,D,Q,I=eliminate(M)
 U=residual(m,7,R[0]);V=residual(s,7,S[0])
 if s==10:V=[x for k,x in P['S'].items() if k!=(4,6,10)]
 b=Counter();accept=set()
 for f,z in W:
  if not f[s-9]:
   accept.add((f,z));b['absent']+=1;continue
  raw=False;ok=False
  for rc,sc in product(U,V):
   for O in compatible(s,R,S,X,M,L,C,D,Q,I,rc,sc,f):
    raw=True
    n = s if s%2 else m # side containing the total XOR has odd size
    E=[0]*(n+1);E[0]=1
    for (q,j),c in zip(X,O):
     A,B=(j,q) if s%2 else (q,j)
     E[A if A%2==B%2 else n-A]+=c
    if linearA(tuple(E),n,z):ok=True;break
   if ok:break
  b['coupled']+=int(raw);b['anchored']+=int(ok)
  if ok:accept.add((f,z))
 print('cut size',s,'feasible',dict(b),'excluded profiles',sorted(set(W)-accept))
 ALL &= accept
print('intersection',len(ALL),'short minimum',min((f[1] for f,z in ALL),default=None))
print('intersection rows',sorted(ALL))
