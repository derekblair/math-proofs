from gen3 import *
from math import comb
import sys
def join(A,B):
 n=len(A)
 f=lambda x:(x&7)|((x&~7)<<(n-3))
 C=list(A)+[f(x) for x in B[3:]]
 for i in range(3):C[i]|=f(B[i])
 for k in range(len(C)):
  for j in range(len(C)):
   if C[j]>>k&1:C[j]|=C[k]
 assert not any(C[j]>>j&1 for j in range(len(C)))
 return C
@lru_cache(None)
def seq(D):
 n=len(D)
 out={}
 for S in permutations(range(n)):
  w=0;g=[];H=[]
  for x in S:
   if D[x]&~w:break
   w|=1<<x
   if x<3:H.append(x);g.append([])
   else:
    if not g:g.append([])
    g[-1].append(x)
  else:
   J=[[]]
   for x in S:
    if x<3:J.append([])
    else:J[-1].append(x)
   out.setdefault(tuple(H),[]).append(J)
 return out
@lru_cache(None)
def event(a,b,i,j):
 return sum(S[i]<[t for t in range(a+b) if t not in S][j] for S in combinations(range(a+b),a))
@lru_cache(None)
def sig(D):
 out={}
 for H,SS in seq(D).items():
  L=[{} for x in D[3:]]
  for J in SS:
   K=tuple(map(len,J))
   for g,V in enumerate(J):
    for i,x in enumerate(V):
     B=L[x-3].setdefault(K,{})
     B[g,i]=B.get((g,i),0)+1
  out[H]=L
 return out
def pair(A,B):
 X,Y=sig(tuple(A)),sig(tuple(B))
 for x in range(len(A)-3):
  for y in range(len(B)-3):
   good=True
   for H, LX in X.items():
    for K,V in LX[x].items():
     for L,W in Y[H][y].items():
      num=den=0
      for (g,i),a in V.items():
       for (h,j),b in W.items():
        if g!=h: den+=60*a*b;num+=60*a*b*(g<h)
        else:
         num+=a*b*event(K[g],L[g],i,j)*(60//comb(K[g]+L[g],K[g]));den+=60*a*b
      if num*3<den or num*3>2*den:good=False;break
     if not good:break
    if not good:break
   if good:return True
 return False
if __name__=='__main__':
 e=int(sys.argv[1]);T=json.load(open('./types.json'))[e]
 A=[[] for _ in T];bad=[0,0]
 for i,j in combinations(range(len(T)),2):
  if vg(join(T[i],T[j])):bad[0]+=1
  elif pair(T[i],T[j]):bad[1]+=1
  else:A[i].append(j)
 print(e,len(T),bad,sum(map(len,A)),flush=True)
 with open(f'./edges{e}','w') as f:
  print(len(T),sum(map(len,A)),file=f)
  for D in T:print(len(D),*D,file=f)
  for i,L in enumerate(A):
   for j in L:print(i,j,file=f)
