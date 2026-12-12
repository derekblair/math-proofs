from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from sympy import symbols,Poly,gcdex,gcd,factorint
from profile import trace,minus,key
X=symbols('x')
def clean(q,m=None):
 if m is not None:q=Poly(q.as_expr(),X,modulus=m)
 while not q.is_zero and q.eval(0)==0:q=q.exquo(Poly(X,X,modulus=m) if m is not None else Poly(X,X))
 while not q.is_zero and q.eval(1)==0:q=q.exquo(Poly(X-1,X,modulus=m) if m is not None else Poly(X-1,X))
 return q
def univ_const(A,d):
 Q=Counter()
 for (i,j,k),v in A.items():
  z=[j,i,i+j][d]
  if k==[1,2,1][d]:Q[z]+=v
 return Q
def norm(q):
 if not q:return ()
 q={i:int(n) for i,n in q.items() if n}
 if not q:return ()
 s=min(q)
 p=clean(Poly(sum(n*X**(i-s) for i,n in q.items()),X))
 a=tuple(map(int,p.all_coeffs()))
 return tuple((-1 if a[0]<0 else 1)*x for x in a)
@lru_cache(None)
def possible(P):
 P=[Poly.from_list(p,X,domain='ZZ') for p in P]
 if not P:return True
 # find one nonzero integer C in Z[X] combination when QQ gcd = 1
 G=P[0];C=1
 for Q in P[1:]:
  s,t,g=gcdex(G,Q)
  D=__import__('math').lcm(*[int(c.q) for f in (s,t,g) for c in f.all_coeffs()])
  G=Poly((D*g).as_expr(),X,domain='ZZ')
 if G.degree():return True
 for p in factorint(abs(int(G.LC()))):
  if p==2:continue
  h=Poly(0,X,modulus=p)
  for f in P:h=gcd(h,clean(f,p))
  if h.is_zero or h.degree()>0:return True
 return False
def possibilities(w):
 L=trace(tuple(map(int,w)));out=set()
 for i,j in combinations(range(len(w)),2):
  h,a,b,A=L[i];k,c,d,B=L[j]
  if h!=k:continue
  P=[]
  for u,(x,y) in enumerate(zip((b,a,a+b),(d,c,c+d))):
   n=Counter({x:1});n[y]-=1
   T=tuple(sorted(set(filter(None,(norm(n),norm(univ_const(minus(A,B),u)))))))
   if not possible(T):break
   P.append(T)
  else:out.add(tuple(P))
 return out
if __name__=='__main__':
 W=('20101201021021210210102102120121','10101201210102102012102101020120')
 A,B=map(possibilities,W)
 print('unavoidability profiles', len(A),len(B))
 rem=[(a,b) for a,b in product(sorted(A),sorted(B)) if all(possible(tuple(sorted(set(u+v)))) for u,v in zip(a,b))]
 print('joint unavoidability',len(rem))
 for x in rem:print(x)
