from cover_forward import search,catalog
from itertools import product
def D(x):return x>=4 and x&(x-1)==0
def hit(S,j,k):
 q={0}
 for _ in range(k):q={x+y for x in q for y in S}
 return any(D(x+j) for x in q)
def good(S):
 return S[0]>=2 and all(hit(S,j,1) for j in (0,1,2)) and hit(S,1,2) and all(hit(S,j,3) for j in (0,1,2,3))
U=set()
for a,d in [(a,1) for a in range(1,9)]+[(6,5),(8,11)]:
 V=tuple(a+j*d for j in range(6))
 if d==1 and good(V):U.add(V)
 for i in range(1,5):
  S=V[:i]+V[i+1:]
  if good(S):U.add(S)
for S in sorted(U,key=lambda x:(len(x),x)):
 q=search(S,gap_sets=(tuple(range(S[-1])),))
 print(S,len(catalog(S)),q,flush=True)
