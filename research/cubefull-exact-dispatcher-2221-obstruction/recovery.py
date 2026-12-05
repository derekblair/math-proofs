#!/usr/bin/env python3
from fractions import Fraction as Q
from collections import Counter
exec(open('obstruction.py').read())
threshold = Q(2221,10000)
for p,q,f,held in [(3,4,c,2),(3,5,b,1)]:
 d=2*p*q+p;eta=h[p,q]
 weights=Counter(q*i+p*j for i in range(p+1) for j in range(q+2))
 assert len(weights)==(p+1)*(q+2)-2
 assert [k for k,v in weights.items() if v==2]==[p*q,p*q+p]
 assert weights[d]==1 and max(weights.values())==2
 Lp=x[0]-eta;Lq=x[q]-eta
 Sp=x[3];Sq=x[q-3]
 assert Lp>Sp and Lq>Sq and x[q-3]<threshold and x[held]<threshold
 out_work=x[q]-q*x[q-3]-(12-p-q)*x[held]
 assert out_work<0
 rates=[f+eta+(p*Lp+q*Lq)/(d+1),
        f+eta+(p*Lp+q*Lq)/d-(p*(Lp-Sp)+q*(Lq-Sq))/(d*d),
        f+eta+Sp]
 assert max(rates)<threshold
 print(p,q,'longer, short contact, full contact',*rates)
