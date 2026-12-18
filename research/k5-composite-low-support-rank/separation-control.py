from itertools import product
from collections import Counter
P=101
def rank(M):
 if not M:return 0
 M=[r[:] for r in M]
 i=0
 for j in range(len(M[0])):
  k=next((k for k in range(i,len(M)) if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i]
  a=pow(M[i][j],-1,P)
  for k in range(i+1,len(M)):
   c=M[k][j]*a%P
   M[k]=[(u-c*v)%P for u,v in zip(M[k],M[i])]
  i+=1
  if i==len(M):break
 return i
def fixture(n):
 G=[(i,j) for i in range(5) for j in range(i+1,5)]
 A=B=list(product(range(n),range(2)))
 C=[(i,0,s) for i,s in product(range(n),range(2))]+[(i,1,0) for i in range(n)]
 D=[(i,0,0) for i in range(n)]+[(i,1,s) for i,s in product(range(n),range(2))]
 E=[(i,) for i in range(n)]
 V=[A,B,C,D,E]
 def S(u,v):return 1+int(u[0]==v[0])
 def w(i,j,u,v):
  if i>j:return w(j,i,v,u)
  if j==4:return S(u,v)
  if (i,j)==(0,1):return int(u[0]==v[0])
  if (i,j)==(2,3):return int(u[1]==v[1])
  if (i,j)==(0,2):
   if v[1]==0:return int(u[1]==v[2])
   return S(u,v) if u[1]==0 else 1
  if (i,j)==(1,2):
   if v[1]==0:return int(u[1]==v[2])
   return pow(S(u,v),-1,P) if u[1]==1 else 1
  if (i,j)==(0,3):
   if v[1]==1:return int(u[1]==v[2])
   return S(u,v) if u[1]==0 else 1
  if (i,j)==(1,3):
   if v[1]==1:return int(1-u[1]==v[2])
   return pow(S(u,v),-1,P) if u[1]==0 else 1
  raise AssertionError()
 rows={(i,j):[(u,v) for u in V[i] for v in V[j] if w(i,j,u,v)] for i,j in G}
 H=[]
 for a,b in rows[0,1]:
  H.append([w(0,2,a,c)*w(1,2,b,c)*w(0,3,a,d)*w(1,3,b,d)%P for c,d in rows[2,3]])
 assert rank(H)==4
 assert rank([[w(2,3,c,d) for d in D] for c in C])==2
 hist=[]
 for (i,j) in G:
  R=[rank([[w(i,k,u,x)*w(j,k,v,x)%P for x in V[k]] for u,v in rows[i,j]]) for k in range(5) if k not in (i,j)]
  assert sorted(R)[1]>=n
  hist.append(R)
 U={g:set() for g in G}; q=0
 for v in product(*V):
  if all(w(i,j,v[i],v[j]) for i,j in G):
   q+=1
   for i,j in G:U[i,j].add((v[i],v[j]))
 assert all(set(rows[g])==U[g] for g in G)
 return sum(map(len,rows.values())),q,hist
E=Q=0
for n in range(1,8):
 e,q,h=fixture(n);E+=e;Q+=q
print(dict(fixtures=7,supportAndCompositeRankTests=14,individualRoleRankTests=210,liveSupportEdges=E,enumeratedK5=Q,lastRankProfile=h))
