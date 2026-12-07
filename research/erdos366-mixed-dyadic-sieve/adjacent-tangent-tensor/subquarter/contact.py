import sympy as S
from math import gcd,lcm
from functools import reduce
s,t=S.symbols('s t')
for p,q in ((3,4),(3,5)):
 exps=[(i,j,S.Rational(j*p-i*q,p)) for i in range(3) for j in range(3)]
 W=S.Matrix([[S.binomial(h,k) for _,_,h in exps] for k in range(8)])
 v=list(W.nullspace()[0]);D=lcm(*(x.q for x in v)); v=[int(x*D) for x in v];G=reduce(gcd,v)
 poly=sum(x//G*s**j*t**i for x,(i,j,_) in zip(v,exps))
 assert sum(S.binomial(h,8)*x for x,(_,_,h) in zip(v,exps))
 fac=S.factor_list(poly,s,t)
 print(p,q,'contact poly:',poly,'factors:',fac)
 assert len(fac[1])==1 and fac[1][0][1]==1
 assert (S.degree(poly,t),S.degree(poly,s))==(2,2)
