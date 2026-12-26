from pathlib import Path
from itertools import combinations
from collections import Counter
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
p=Path(__file__).parent
# Load just the model-independent exact residual census and full-code tests.
source=(p/'rank-eight-d160-w13-coupled-nine-residual.py').read_text()
with redirect_stdout(StringIO()):exec(source.split('def fold(x):')[0])
F=[(tuple(v),z) for v in solve(27,9,255,10) if not v[0] and (z:=er(v)) is not None]
assert len(F)==13
R=residual(17,7,5)
# Exact distributions of an affine rank-seven ten-site side with no coloops.
S=Counter()
for a,b in combinations((w for w in range(1024) if w.bit_count() in (4,6,8,10)),2):
 if (a|b)!=1023 or (a^b).bit_count() not in (4,6,8,10):continue
 t=tuple(sorted(x.bit_count() for x in (a,b,a^b)))
 if t in S:continue
 C=Counter(min(w.bit_count(),10-w.bit_count()) for w in range(1,512) if (w&a).bit_count()%2==0 and (w&b).bit_count()%2==0)
 assert sum(C.values())==127 and not C[1]
 S[t]=tuple(C[i] for i in range(2,6))
print('full profiles with no nine-site side',len(F),'opposite residual profiles',len(R),'ten-site types',sorted(S.items()),flush=True)
for r in R[:2]:print('residual',r)
from fractions import Fraction
from math import lcm
X=[(q,j) for q in range(5,9) for j in range(2,6) if (17-2*q)+(10-2*j)<=7]
fold=lambda w:min(w,27-w)
L=[(fold(q+j),fold(q+10-j)) for q,j in X]
M=[[int(q==h) for q,j in X] for h in range(5,9)]
M.extend([int(j==h) for q,j in X] for h in range(2,6))
M.extend([(x==h)+(y==h) for x,y in L] for h in range(10,14))
V=len(X); T=len(M)
Q=[[Fraction(c) for c in row+[int(i==j) for j in range(T)]] for i,row in enumerate(M)]
P=[]
for c in range(V):
 f=next((j for j in range(len(P),T) if Q[j][c]),None)
 if f is None:continue
 r=len(P);P.append(c)
 Q[r],Q[f]=Q[f],Q[r]
 q=Q[r][c];Q[r]=[x/q for x in Q[r]]
 for j in range(T):
  if j!=r and (a:=Q[j][c]):Q[j]=[x-a*y for x,y in zip(Q[j],Q[r])]
D=lcm(*(a.denominator for row in Q for a in row))
C=[i for i in range(V) if i not in P]
print('rank',len(P),'free columns',[X[i] for i in C],'denominator',D)
Q=[[int(a*D) for a in row] for row in Q]
I=[tuple((j,a) for j,a in enumerate(row[V:]) if a) for row in Q]
def feasible(r,s,f):
 t=r+s+(f[1]-1,)+f[2:]
 b=[sum(a*t[j] for j,a in row) for row in I]
 if any(b[len(P):]):return False
 caps=[min(r[X[c][0]-5],s[X[c][1]-2]) for c in C]
 for Vv in product(*(range(a+1) for a in caps)):
  out=[0]*V
  for i,x in zip(C,Vv):out[i]=x
  for k,i in enumerate(P):
   a=b[k]-sum(Q[k][c]*out[c] for c in C)
   if a<0 or a%D:break
   out[i]=a//D
  else:
   assert all(sum(a*v for a,v in zip(row,out))==w for row,w in zip(M,t))
   return True
 return False
H={}
for ty,c in sorted(S.items()):
 B={(f,z) for f,z in F if any(feasible(r,c,f) for r in R)}
 H[ty]=B
 print('no-coloop type',ty,'surviving full profiles',sorted(B))
W=set().union(*H.values())
print('total survivor profiles',len(W),'min count10 if any',min((v[1] for v,z in W),default=None))
