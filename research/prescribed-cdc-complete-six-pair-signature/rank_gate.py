from collections import Counter
from fractions import Fraction
from itertools import combinations,product
K=tuple(combinations(range(6),2))
def normalized_duals():
 return [(0,*row) for row in product(range(4),repeat=5) if any(row)]
def terms(G):
 for z in normalized_duals():
  forced=[(0,2,1,3)[z[u]^z[v]] for u,v in G if z[u]!=z[v]]
  k=len(forced)
  if k<2:yield k,-1;continue
  d=0
  for c in forced:d^=c
  e=k-2+int(bool(d or k>=3 and len(set(forced))==1))
  yield k,e
def mass(G):
 out=Counter(terms(G));p=Fraction(0)
 for (k,e),n in out.items():p+=n*(Fraction(1,3*(1<<e)) if k>=2 else Fraction(1,3) if k else 1)
 return out,p
if __name__=='__main__':
 print('complete',mass(K))
 assert mass(K)[1]==Fraction(1753,2048)
 print('one edge deleted',mass(K[1:]))
 assert mass(K[1:])[1]==Fraction(1351,1024)
