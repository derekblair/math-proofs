from pathlib import Path
from itertools import product
from math import comb
from collections import Counter
from runpy import run_path
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
def K(n,j,a):
 return sum((-1)**i*comb(a,i)*comb(n-a,j-i) for i in range(max(0,j-n+a),min(j,a)+1))
def residual(n,d,low):
 tail=n//2
 S=list(range(low,tail+1))
 L=[(n-2*a)**2-(n-2*tail)**2 for a in S]
 A=[[K(n,j,0)+K(n,j,n),*(2*K(n,j,a) for a in S)] for j in range(0,n+1,2)]
 W=[]
 def rec(t,c,m,x):
  if t==len(S)-2:
   k,j=divmod(m,L[t])
   if j or k>c:return
   V=x+(k,c-k)
   if all((v:=a+sum(b*c for b,c in zip(y,V)))>=0 and v%(2<<d)==0 for a,*y in A):W.append(V)
   return
  for k in range(min(c,m//L[t])+1):rec(t+1,c-k,m-k*L[t],x+(k,))
 rec(0,(1<<d)-1,(1<<d)*n-n*n-((1<<d)-1)*(n-2*tail)**2,())
 return W
R=residual(18,7,5)
print('18-site residual count',len(R),flush=True)
X=[(q,j) for q in range(5,10) for j in range(1,5) if (18-2*q)+(9-2*j)<=9]
print('available columns',X,flush=True)
G={0,16,32,64,128,256,-16,-32,-64,-128}
def er(v):
 E={0:1}|{(a if a%2==0 else 27-a):x for a,x in enumerate(v,9)}
 z=27-sum(w*c for w,c in E.items())//128
 if z not in (0,1) or sum(w*c for w,c in E.items())!=128*(27-z):return
 if sum(c*(-1)**(w//2) for w,c in E.items()) not in G:return
 U=[sum(c*K(27-z,j,w) for w,c in E.items()) for j in range(28-z)]
 if all(t>=0 and t%256==0 for t in U) and U[1]==U[2]==0:return z
A=[(tuple(v),z) for v in solve(27,9,255,10) if v[0] and (z:=er(v)) is not None]
print('full profiles with c9 positive',len(A))
def fold(x):return min(x,27-x)
L=[(fold(q+j),fold(q+9-j)) for q,j in X]
for i,t in enumerate(zip(X,L)):print(i,t)
mat=[[int(q==r) for q,j in X] for r in range(5,10)]
mat.extend([int(j==a) for q,j in X] for a in range(1,5))
mat.extend([(x==a)+(y==a) for x,y in L] for a in range(9,14))
from fractions import Fraction
from math import lcm
Q=[[Fraction(c) for c in row+[int(i==j) for j in range(14)]] for i,row in enumerate(mat)]
P=[]
for c in range(14):
 f=next((j for j in range(len(P),14) if Q[j][c]),None)
 if f is None:continue
 r=len(P);P.append(c)
 Q[r],Q[f]=Q[f],Q[r]
 q=Q[r][c];Q[r]=[x/q for x in Q[r]]
 for j in range(14):
  if j!=r and (a:=Q[j][c]):Q[j]=[x-a*y for x,y in zip(Q[j],Q[r])]
assert P==list(range(11))
D=lcm(*(a.denominator for row in Q for a in row))
V=[[int(a*D) for a in row] for row in Q]
I=[tuple((j,a) for j,a in enumerate(row[14:]) if a) for row in V]
C=[row[11:14] for row in V[:11]]
def dot(B,v):return sum(a*v[j] for j,a in B)
def ceil(a,b):return -((-a)//b)
def feasible(r,s,f):
 targets=r+s+(f[0]-1,)+f[1:]
 if any(dot(a,targets) for a in I[11:]):return
 b=[dot(a,targets) for a in I[:11]]
 # Fix two free integer columns and solve the third by one interval.
 lim0=min(r[4],s[1],f[2]//2)
 lim1=min(r[4],s[2],f[3]//2)
 lim2=min(r[4],s[3],f[4]//2)
 for x in range(lim0+1):
  for y in range(min(lim1,r[4]-x)+1):
   lo=0;hi=min(lim2,r[4]-x-y)
   rhs=[]
   for z,(a,e,c) in zip(b,C):
    t=z-a*x-e*y
    rhs.append((t,c))
    if c>0:hi=min(hi,t//c)
    elif c<0:lo=max(lo,ceil(t,c))
    elif t<0:break
    if lo>hi:break
   else:
    for z in range(lo,min(hi+1,lo+D)):
     Q=[t-c*z for t,c in rhs]
     if any(t%D for t in Q):continue
     out=tuple(t//D for t in Q)+(x,y,z)
     assert all(v>=0 for v in out)
     assert all(sum(a*t for a,t in zip(row,out))==e for row,e in zip(mat,targets))
     return out
print('free columns',X[11:],'denominator',D)
stats={}
for circuit,c in [(4,(5,16,40,66)),(6,(3,18,46,60)),(8,(1,28,28,70))]:
 W={}
 for v,z in A:
  B=[r for r in R if feasible(r,c,v) is not None]
  if B:W[v,z]=B
 stats[circuit]=set(W)
 print('circuit',circuit,'full profiles',len(W),'punctured',sum(z for v,z in W),'minimum short',min(sum(v[:2]) for v,z in W),
       'largest c9',max(v[0] for v,z in W),'residual profiles',len(set().union(*map(set,W.values()))))
for z in (0,1):
 print('puncture',z,'c9-positive any full-rank nine-site profile count',
       len({v for h in stats.values() for v,k in h if k==z}))
print('profiles by circuit availability',Counter(tuple(c for c,u in stats.items() if (v,z) in u) for v,z in A))
impossible=set(A)-set().union(*stats.values())
print('no full-rank nine-site circuit',sorted(impossible))
print('forced deficient-line count divisible by three',(sorted((v,z) for v,z in impossible if v[0]%3==0 and z==0)))
