from collections import Counter
from math import comb
from itertools import permutations,product
def states(p):
 n=len(p)
 if n==1:return (Counter({0:1}),Counter({1:1}),Counter({1:1}),Counter())
 E=[(i,i+1)for i in range(n-1)]+[(n+i,n+i+1)for i in range(n-1)]+[(i,n+p[i])for i in range(n)]
 rem=Counter(v for e in E for v in e);G=[[]for _ in range(2*n)]
 out=[]
 for typ in range(3):
  S=(0,n)if typ==1 else (n-1,2*n-1)if typ==2 else (0,n,n-1,2*n-1)
  C=[Counter()for _ in range(2)]
  D=[2-int(i in S)for i in range(2*n)]
  def rec(j,h):
   if j==len(E):
    seen=set()
    def follow(x):
     while x not in seen:
      seen.add(x)
      f=[a for a in G[x]if a not in seen]
      if not f:break
      x=f[0]
     return x
    a=follow(S[0])
    if typ==0:
     if a==S[1]:assert follow(S[2])==S[3];k=1
     else:assert follow(S[1])in S[2:];k=0
    else:assert a==S[1];k=0
    if len(seen)==2*n:C[k][h]+=1
    return
   a,b=E[j]
   rem[a]-=1;rem[b]-=1
   if D[a]<=rem[a] and D[b]<=rem[b]:rec(j+1,h)
   if D[a] and D[b]:
    G[a].append(b);G[b].append(a);D[a]-=1;D[b]-=1
    rec(j+1,h+(j>=2*n-2))
    G[a].pop();G[b].pop();D[a]+=1;D[b]+=1
   rem[a]+=1;rem[b]+=1
  rec(0,0)
  out.append(C)
 return out[0][0],out[1][0],out[2][0],out[0][1]
def mul(a,b):
 c=Counter()
 for i,x in a.items():
  for j,y in b.items():c[i+j]+=x*y
 return c
dct={}
for n in range(1,5):
 for p in permutations(range(n)):dct[p]=states(p)
for p,q in product(dct,repeat=2):
 T,L,R,D=dct[p];t,l,r,d=dct[q]
 F=states(p+tuple(len(p)+i for i in q))
 assert F==(mul(T,t),mul(T,l),mul(R,t),mul(D,t)+mul(T,d)+mul(L,r))
print('literal full weighted interface checks',len(dct)**2)
for t in range(1,9):
 p=tuple(2*(t-1-j)+e for j in range(t)for e in range(2))
 _,L,R,_=states(p)
 assert L==R==Counter({2*t-j:comb(t,j)for j in range(1,t+1,2)})
print('literal reverse brick polynomial t=1..8')
