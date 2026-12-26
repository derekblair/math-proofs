# Stage 2 of the round-19 Minkowski test: rerun the crude survivors with Fb = exact max ||E_bad||^2,
# using the balance condition with the lateral lambda-vector (maxF from reg7_exact.py).
from reg7_mink import *
from reg7_exact import maxF
import sys
from collections import Counter
for k in (3,4):
    P=profiles(k)
    surv=[p for p in P if not test(p,F(6*(p['n2']+p['n4'])**2,5),Neps_hi(p['e']))]
    left=[];inf=0
    for p in surv:
        Fb=maxF(p)
        if Fb is None: inf+=1; continue
        if not test(p,Fb,Neps_hi(p['e'])): left.append((p,Fb))
    print("k",k,"stage1",len(surv),"infeasible",inf,"stage2 survivors",len(left),Counter(p['e'] for p,_ in left)); sys.stdout.flush()
    for p,Fb in left[:10]:
        print("   ",p,"Fb",Fb,"U",float(U(p)),"LB",float(LB(p)))
