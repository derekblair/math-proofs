import random,itertools
from fractions import Fraction

def edges(W,S,types=None):
 n=len(W); types=types or [0]*n
 return [(('r',i),('c',types[i],j),W[i][j]) for i in S for j in S if i!=j]

def oracle(W,S,types=None):
 # literal rational Gaussian elimination of f_i+g_type,j=w_ij
 E=edges(W,S,types); vs=sorted({v for a,b,w in E for v in (a,b)},key=str); ix={v:i for i,v in enumerate(vs)}
 A=[]
 for a,b,w in E:
  row=[Fraction(0)]*(len(vs)+1); row[ix[a]]=row[ix[b]]=1; row[-1]=Fraction(w); A.append(row)
 rank=0
 for c in range(len(vs)):
  p=next((r for r in range(rank,len(A)) if A[r][c]),None)
  if p is None:continue
  A[rank],A[p]=A[p],A[rank]; v=A[rank][c];A[rank]=[x/v for x in A[rank]]
  for r in range(rank+1,len(A)):
   v=A[r][c]
   if v:A[r]=[x-v*y for x,y in zip(A[r],A[rank])]
  rank+=1
 return not any(not any(row[:-1]) and row[-1] for row in A)

def witness(W,S,types=None):
 E=edges(W,S,types); adj={}; weights={}
 for a,b,w in E:
  adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a);weights[frozenset((a,b))]=w
 p={};parent={}
 def defect(C):return sum((-1)**k*weights[frozenset((C[k],C[(k+1)%len(C)]))] for k in range(len(C)))
 for root in adj:
  if root in p:continue
  p[root]=0;parent[root]=None; todo=[root]
  for a in todo:
   for b in adj[a]:
    w=weights[frozenset((a,b))]
    if b not in p:p[b]=w-p[a];parent[b]=a;todo.append(b)
    elif p[a]+p[b]!=w:
     pa=[]; x=a
     while x is not None:pa.append(x);x=parent[x]
     pb=[];x=b
     while x not in pa:pb.append(x);x=parent[x]
     C=pa[:pa.index(x)+1]+pb[::-1]
     assert len(C)%2==0 and defect(C)
     while True:
      chord=next(((i,j) for i in range(len(C)) for j in range(i+2,len(C)) if (i,j)!=(0,len(C)-1) and frozenset((C[i],C[j])) in weights),None)
      if chord is None:break
      i,j=chord;C1=C[i:j+1];C2=C[j:]+C[:i+1]
      assert defect(C1) or defect(C2)
      C=C1 if defect(C1) else C2
     physical={v[-1] for v in C}
     assert len(C) in (4,6) and len(physical)<=4
     if len(C)==6:assert len(physical)==3
     assert not oracle(W,physical,types) # retained induced block obstruction
     return physical
 return None

def recognize(W,m,types=None):
 def rec(S,k):
  C=witness(W,S,types)
  if C is None:return S
  if not k:return None
  for v in sorted(C):
   ans=rec(S-{v},k-1)
   if ans is not None:return ans
  return None
 return rec(set(range(len(W))),m)

def brute(W,m,types=None):
 n=len(W)
 return any(oracle(W,set(range(n))-set(D),types) for k in range(m+1) for D in itertools.combinations(range(n),k))

rng=random.Random(181); trials=0
for n in range(1,8):
 for case in range(60):
  W=[[rng.randrange(-4,5) for j in range(n)] for i in range(n)]
  if case%3==0:
   f=[rng.randrange(-3,4) for _ in range(n)];g=[rng.randrange(-3,4) for _ in range(n)]
   W=[[f[i]+g[j] for j in range(n)]for i in range(n)]
   if case%2:W[rng.randrange(n)][rng.randrange(n)]+=1
  for types in (None,[rng.randrange(3) for _ in range(n)]):
   for m in range(min(3,n)+1):
    ans=recognize(W,m,types); expected=brute(W,m,types)
    assert (ans is not None)==expected,(n,case,m,types)
    if ans is not None:assert oracle(W,ans,types) and n-len(ans)<=m
    trials+=1
print('PASS',trials,'random/structured instances, n=1..7, m=0..3, ordinary and fixed-row-type; exact Gaussian subset oracle')
