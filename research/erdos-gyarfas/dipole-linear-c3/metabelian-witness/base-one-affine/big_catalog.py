from resultant import *
from sympy import factor_list,resultant
from math import prod
W=('20101201021021210210102102120121','10101201210102102012102101020120')
PAIRS=tuple(p for p in combinations(range(32),2) if p[0]%2==p[1]%2)
Ls=[trace(tuple(map(int,w))) for w in W]
def catalog(d):
 constraints=[]
 for L in Ls:
    U=[]
    for i,j in PAIRS:
      h,a,b,A=L[i];k,c,e,B=L[j]
      x,y=((b,e),(a,c),(a+b,c+e))[d]
      n=Counter({x:1});n[y]-=1
      U.append(tuple(sorted(set(filter(None,(norm(n),norm(univ_const(minus(A,B),d))))))))
    constraints.append(U)
 polys=sorted({q for U in constraints for Q in U for q in Q})
 F={};primes=set()
 def prem(k):
    primes.update(p for p in factorint(abs(int(k))) if p!=2)
 for f in polys:
    P=Poly.from_list(f,X,domain='ZZ');k,fac=factor_list(P)
    F[f]=set(q for q,i in fac)
    prem(k);prem(P.LC());prem(P.eval(0));prem(P.eval(1))
 # Dis distinct primitive irreducibles may merge in characteristic p.
 factors={q for fs in F.values() for q in fs}
 for a,b in combinations(factors,2):prem(resultant(a,b))
 def gen(F,factors):
    roots=list(factors)+[None]
    return {tuple((sum(1<<i for i,Q in enumerate(rows) if all(F[q] is None or f in F[q] for q in Q)),) for rows in constraints) for f in roots}
 A=gen(F,factors)
 for p in sorted(primes):
    G={};factors=set()
    for f in polys:
      q=clean(Poly.from_list(f,X),p)
      if q.is_zero:G[f]=None
      else:
        G[f]={r for r,i in factor_list(q)[1]}
        factors.update(G[f])
    A.update(gen(G,factors))
 print('coordinate',d,'polys',len(polys),'exceptions',len(primes),'max prime',max(primes),'masks',len(A),flush=True)
 return sorted(A)
if __name__=='__main__':
 for d in range(3):catalog(d)
