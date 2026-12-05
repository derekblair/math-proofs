from fractions import Fraction as F
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gso(B):
 n=len(B)
 W=[];G=[];mu=[[F(0)]*n for _ in B]
 for i,b in enumerate(B):
  w=list(map(F,b))
  for j,z in enumerate(W):
   r=F(dot(b,z),G[j]);mu[i][j]=r
   w=[x-r*y for x,y in zip(w,z)]
  W.append(w);G.append(dot(w,w))
 return W,G,mu
def lll(B):
 B=[list(map(int,b)) for b in B]
 n=len(B);T=[[int(i==j) for j in range(n)] for i in range(n)]
 k=1;W,G,mu=gso(B)
 while k<n:
  for j in range(k-1,-1,-1):
   v=round(mu[k][j])
   if v:
    B[k]=[x-v*y for x,y in zip(B[k],B[j])]
    T[k]=[x-v*y for x,y in zip(T[k],T[j])]
    W,G,mu=gso(B)
  if G[k]>=(F(3,4)-mu[k][k-1]**2)*G[k-1]:
   k+=1
  else:
   B[k-1],B[k]=B[k],B[k-1];T[k-1],T[k]=T[k],T[k-1]
   W,G,mu=gso(B);k=max(k-1,1)
 assert all(abs(mu[i][j])<=F(1,2) for i in range(n) for j in range(i))
 assert all(G[i]>=(F(3,4)-mu[i][i-1]**2)*G[i-1] for i in range(1,n))
 return B,T
