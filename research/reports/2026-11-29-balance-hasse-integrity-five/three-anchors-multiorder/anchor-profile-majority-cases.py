from itertools import combinations,product,permutations
from functools import cache
raw=[(1,d) for d in product(range(3),repeat=3)]+[(2,d) for d in product(range(5),repeat=3)]
def profile(t,L):
 n,D=t;A=[0]*n;B=[4]*n
 for i,d in enumerate(D):
  if not d:continue
  k=(d-1)//2;j=L.index(i)+1
  if d%2:A[k]=max(A[k],j)
  else:B[k]=min(B[k],j)
 if n==2:B[0]=min(B);A[1]=max(A)
 return tuple(zip(A,B)) if all(a<b for a,b in zip(A,B)) else None
@cache
def placement(T):
 E=[range(l,h) for l,h in T]
 return tuple((A,2 if len(A)==2 and A[0]!=A[1] else 1,tuple(A.count(i) for i in range(4))) for A in product(*E) if len(A)==1 or A[0]<=A[1])
@cache
def anchorBalanced(T,i,a):
 F=placement(T);D={};N={}
 for G,z,M in F:
  D[M]=D.get(M,0)+z
  if G[i]<=a:N[M]=N.get(M,0)+z
 return all(d<=3*N.get(M,0)<=2*d for M,d in D.items())
@cache
def coeffPair(T,S,i,j):
 D={};N={}
 for A,x,n in placement(T):
  for B,y,m in placement(S):
   M=tuple(a+b for a,b in zip(n,m));z=x*y
   D[M]=D.get(M,0)+z
   if A[i]==B[j]:
    at=2*i-1 if len(A)==2 and A[0]==A[1] else 0
    bt=2*j-1 if len(B)==2 and B[0]==B[1] else 0
    q=((3,4,5),(2,3,4),(1,2,3))[at+1][bt+1]
   else:q=6 if A[i]<B[j] else 0
   N[M]=N.get(M,0)+z*q
 return all(2*d<=N.get(M,0)<=4*d for M,d in D.items())
def compat(t,u):
 m=len(t[0]);n=len(u[0])
 return all(not (
    all(P[a]==Q[b] for P,Q in zip(t,u)) and
    ((m==1 or n==1 or a==b) or all(coeffPair(P,Q,a,b) for P,Q in zip(t,u)))
 ) for a in range(m) for b in range(n))
def closure(E,*T):
 n=3;A=[set() for _ in range(3)]
 for a,b in E:A[a].add(b)
 edges=[]
 for m,d in T:
  A+=[set() for _ in range(m)]
  if m==2:edges.append((n,n+1))
  for i,k in enumerate(d):
   if k:edges.append((i,n+(k-1)//2) if k%2 else (n+(k-1)//2,i))
  n+=m
 for i,j in edges:A[i].add(j)
 for k in range(n):
  for i in range(n):
   if k in A[i]:A[i]|=A[k]
 if any(i in S for i,S in enumerate(A)):return None
 if any(any(j in A[k] for k in A[i]) for i,j in edges):return None
 return A

def good_robust(E,t,u):
 A=closure(E,t,u)
 if A is None:return True
 n=len(A);D=[{i for i in range(n) if j in A[i]} for j in range(n)]
 def chain(V):return all(a in A[b] or b in A[a] for a,b in combinations(V,2))
 def signature(i):return (A[i]&{0,1,2},D[i]&{0,1,2})
 for i in range(3,3+t[0]):
  for j in range(3+t[0],n):
   if signature(i)!=signature(j):continue
   if D[i]==D[j] and chain(A[i]-A[j]) and chain(A[j]-A[i]):return True
   if A[i]==A[j] and chain(D[i]-D[j]) and chain(D[j]-D[i]):return True
 return False
from fractions import Fraction as F

def solve(M):
 n=len(M);A=[[F(x) for x in row] for row in M]
 for i in range(n):
  j=next((j for j in range(i,n) if A[j][i]),None)
  if j is None:return
  A[i],A[j]=A[j],A[i]
  z=A[i][i];A[i]=[x/z for x in A[i]]
  for j in range(n):
   if j!=i and A[j][i]:
    z=A[j][i];A[j]=[x-z*y for x,y in zip(A[j],A[i])]
 return tuple(a[-1] for a in A)

def vertices(L,maj):
 m=len(L);rows=[tuple(int(j==i) for j in range(m))+(0,) for i in range(m)]
 rows.extend(tuple(int(P.index(a)<P.index(b)) for P in L)+(F(2,3),) for a,b in combinations(maj,2))
 V=set()
 for S in combinations(rows,m-1):
  o=solve([(1,)*m+(1,)]+list(S))
  if o is not None and all(sum(x*y for x,y in zip(v,o))>=v[-1] for v in rows):V.add(o)
 return tuple(V)

def expect(w,D):return sum(a*b for a,b in zip(w,D))

@cache
def anchorRange(T,i,a):
 F0=placement(T);D={};N={}
 for G,z,M in F0:
  D[M]=D.get(M,0)+z
  if G[i]<=a:N[M]=N.get(M,0)+z
 vals=[F(N.get(M,0),d) for M,d in D.items()]
 return min(vals),max(vals)

@cache
def pairRange(T,S,i,j):
 D={};N={}
 for A,x,n in placement(T):
  for B,y,m in placement(S):
   M=tuple(a+b for a,b in zip(n,m));z=x*y
   D[M]=D.get(M,0)+z
   if A[i]==B[j]:
    at=2*i-1 if len(A)==2 and A[0]==A[1] else 0
    bt=2*j-1 if len(B)==2 and B[0]==B[1] else 0
    q=((3,4,5),(2,3,4),(1,2,3))[at+1][bt+1]
   else:q=6 if A[i]<B[j] else 0
   N[M]=N.get(M,0)+z*q
 vals=[F(N[M],6*d) for M,d in D.items()]
 return min(vals),max(vals)

cases=(
 ((),(0,1,2)),
 (((0,1),),(0,1,2)), (((0,1),),(0,2,1)),
 (((0,1),(0,2)),(0,1,2)),
 (((0,1),(1,2)),(0,1,2)),
)
from contextlib import redirect_stdout
for ti,(E,maj) in enumerate(cases):
 L=tuple(P for P in permutations(range(3)) if all(P.index(a)<P.index(b) for a,b in E))
 W=vertices(L,maj)
 def bounds(vals):
  lo,hi=tuple(zip(*vals))
  return all(expect(w,lo)>=F(1,3) and expect(w,hi)<=F(2,3) for w in W)
 def goodA(P):
  return any(bounds(tuple(anchorRange(T,i,o.index(a)) for T,o in zip(P,L))) for i in range(len(P[0])) for a in range(3))
 def goodP(P,Q):
  return any(bounds(tuple(pairRange(T,S,i,j) for T,S in zip(P,Q))) for i in range(len(P[0])) for j in range(len(Q[0])))
 PP={tuple(profile(t,l) for l in L):t for t in raw if closure(E,t) is not None}
 V=sorted(P for P in PP if all(p is not None for p in P) and not goodA(P))
 B={i:sum(1<<j for j in range(i+1,len(V)) if compat(V[i],V[j]) and not good_robust(E,PP[V[i]],PP[V[j]]) and not goodP(V[i],V[j])) for i in range(len(V))}
 @cache
 def count(R):
  if not R:return 1,0,(1,)
  i=(R&-R).bit_length()-1;rr=R^(1<<i);k=len(V[i][0])
  a,m,c=count(rr);b,n,d=count(rr&B[i]);x=list(c)
  x += [0]*max(0,k+len(d)-len(x))
  for j,z in enumerate(d):x[k+j]+=z
  return a+b,max(m,k+n),tuple(x)
 a,n,c=count((1<<len(V))-1)
 with open(f'majority-{ti}.txt','w') as fl,redirect_stdout(fl):
  print(len(L),len(V),a,sum(c[12:]),n+3)
  print(*maj)
  for o in L:print(*o)
  for i,P in enumerate(V):
   print(len(P[0]),B[i],*(z for T in P for x in T for z in x))
 print(E,'maj',maj,'orders',len(L),'LP vertices',len(W),'types',len(V),'states',a,'max',n+3,'high',sum(c[12:]),'cache',count.cache_info(),flush=True)
