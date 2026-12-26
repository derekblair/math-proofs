# Is the LP relaxation already infeasible? If so, a Farkas certificate can be checked exactly later.
import core_exact as C, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from collections import Counter
import scipy.optimize as so
orig=so.milp
def lp(*a,**k):
    k['integrality']=np.zeros(len(a[0])); return orig(*a,**k)
C.milp=lp
for name,prof in C.PROF.items():
    n2,n4=prof[0],prof[1]; st=Counter()
    def gen(rem,start,cur):
        if rem==0: yield dict(cur); return
        for qi in range(start,15):
            for c in range(1,rem+1):
                cur[C.Q[qi]]=c; yield from gen(rem-c,qi+1,cur); del cur[C.Q[qi]]
    for a in gen(n2,0,{}):
        aa={q:a.get(q,0) for q in C.Q}
        if sum(C.L(x) for x in aa.values())>n4: continue
        s,_=C.feasible(prof,aa); st[s]+=1
    print(name,"LP-relaxation statuses (2 = infeasible, 0 = feasible):",dict(st),flush=True)
