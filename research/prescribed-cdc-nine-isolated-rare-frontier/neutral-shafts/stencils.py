from itertools import product,permutations
from collections import Counter
D=(1,2,3);A=range(4)
def transfer(w):
 z=[set() for _ in range(9)]
 for W in product(D,repeat=len(w)+1):
  if any(v==u for v,u in zip(W,W[1:])):continue
  q=0
  for i,k in enumerate(w):
   if k=='1':q^=W[i]^W[i+1]
  z[(W[0]-1)*3+W[-1]-1].add(q)
 return tuple(tuple(sorted(u)) for u in z)
Q=[transfer('0'*i+'1'+'0'*j) for i,j in product(range(3),repeat=2)]
O=[transfer('0'*i) for i in range(3)]
def E(T,x,y):return T[(x-1)*3+y-1]
def pair(F,G):
 return any(set(E(F,1,a))&set(E(G,b,3)) for a,b in ((1,3),(3,1))) # middle unused hue 2; middle arms hues 1,3
def star(F,G,H):
 return any(x^y^z==0 for a,b,c in permutations(D) for x in E(F,1,a) for y in E(G,2,b) for z in E(H,3,c))
def line(F,G,H,w):
 x,p,q,z=w
 return any(u^v^t==0 for a,b in product(D,repeat=2) if a!=p and b!=q
            for u in E(F,x,a) for v in E(G,a^p,b^q) for t in E(H,b,z))
def quartets(F,G,H):
 patterns=((1,1,2,2),(1,2,1,2),(1,2,2,1))
 ok=tuple(line(F,G,H,w) for w in patterns)
 return sum(1<<i for i in range(3) if all(ok[j] for j in range(3) if i!=j)),ok
if __name__=='__main__':
 print('distinct transfer profiles',len(set(Q)))
 for n in range(9):print(n,n//3,n%3,Q[n][0],Q[n][1])
 Fbad=[(i,j) for i,j in product(range(9),repeat=2) if not pair(Q[i],Q[j])]
 print('pairs fail',len(Fbad),Fbad)
 Sbad=[(i,j,k) for i,j,k in product(range(9),repeat=3) if not star(Q[i],Q[j],Q[k])]
 print('stars fail',len(Sbad),Sbad[:15])
 count=Counter(quartets(Q[i],Q[j],Q[k])[0] for i,j,k in product(range(9),repeat=3))
 print('path triple counts',dict(sorted(count.items())))
 for mid in range(3):
  count=Counter(quartets(Q[i],O[mid],Q[j])[0] for i,j in product(range(9),repeat=2))
  print('gapped pair type',mid,dict(sorted(count.items())))
