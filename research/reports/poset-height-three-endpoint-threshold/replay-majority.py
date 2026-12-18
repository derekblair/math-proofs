from itertools import combinations
def chk(A):
 m=max(r for l,r in A)
 if set(l for l,r in A)!=set(range(1,m+1)) or set(r for l,r in A)!=set(range(1,m+1)):return None
 n=len(A);N=1<<n
 P=[sum(1<<i for i,(l,r) in enumerate(A) if r<L) for L,R in A]
 E=[0]*N;F=[0]*N;E[-1]=F[0]=1
 def opts(s):
  q=(N-1)^s
  while q:
   b=q&-q;q-=b;i=b.bit_length()-1
   if not P[i]&~s:yield i,b
 for s in range(N-2,-1,-1):
  if not all(not(P[i]&~s) for i in range(n) if s>>i&1):continue
  E[s]=sum(E[s|b] for i,b in opts(s))
 if E[0]<=1:return None
 C=[[0]*n for _ in A]
 for s in range(N):
  if not F[s]:continue
  for i,b in opts(s):
   t=s|b;F[t]+=F[s];w=F[s]*E[t];q=(N-1)^t
   while q:
    d=q&-q;q-=d;C[i][d.bit_length()-1]+=w
 o=sorted(range(n),key=lambda i:sum(2*c>E[0] for c in C[i]),reverse=True)
 if any(2*C[i][j]<=E[0] for a,i in enumerate(o) for j in o[a+1:]):return False
 adj=max(C[j][i] for i,j in zip(o,o[1:]))
 if 3*adj<E[0]:
  raise Exception(A,o,adj,E[0])
 return True
for m in range(2,9):
 V=[(l,r) for l in range(1,m+1) for r in range(l,m+1)]
 if m<=5: Q=((V[i] for i in range(len(V)) if S>>i&1) for S in range(1,1<<len(V)))
 else:
  Q=[]
  for l,r in V:
   if not(1<l<=r<m):continue
   for a in [False,True]:
    for b in [False,True]:
     for i in [False,True]:
      Q.append([(l,r)]+[(1,k) for k in range(1,m) if k!=r or a]+[(k,m) for k in range(2,m+1) if k!=l or b]+([(1,m)] if i else []))
 rs=[chk(list(A)) for A in Q]
 print(m,rs.count(True),rs.count(False),flush=True)
