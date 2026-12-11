# Round 26: exact count-level integer program for the hard-core profiles P1, P2 (cp = cp3 = e = 0, w = k for all types).
# PROVED constraints at a root v of such a profile:
#  (C1) coverage: for each branch i, #{x in N4 : i in S(x)} = 125, since f_x(i) <= 1 here and loss_i = 0.
#  (C2) N4-internal edges need S(x) u S(x') = [6] (clique condition). So:
#       a V2 on Q is adjacent only to V4 with support Q^c (4 such edges each);
#       a V4 with support Q^c (q = 2) is adjacent to V2 on Q, to T-vertices with T containing Q, or to V4 with support
#       containing Q (E44 = 0 in P1/P2, so none);
#       T-vertices (q = 3) are adjacent to complementary T-vertices or to V4 with Q in T.
#  (C3) class totals: E33, E34, E24 from the profile.
#  (C4) KST: the V2(Q)-V4(Q) graph is C4-free with V4 degree <= 2, so b_Q >= L(a_Q):
#       L = 0, 4, 7, 9, 10, 10, 12, 14 for a = 0..7  (2 d2 + d1 = 4a, d2 <= C(a,2), b >= d1 + d2).
# Enumerate every placement a of the V2 vertices on pairs with sum_Q L(a_Q) <= n4, and test integer feasibility.
import itertools, sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
B=range(6); T=list(itertools.combinations(B,3)); Q=list(itertools.combinations(B,2))
comp=lambda t: tuple(sorted(set(B)-set(t)))
def L(a):
    if a==0: return 0
    best=None
    for d2 in range(0,a*(a-1)//2+1):
        d1=4*a-2*d2
        if d1<0: break
        b=d1+d2; best=b if best is None else min(best,b)
    return best
def feasible(prof,a):
    n2,n4,n3,E33,E34,E24=prof
    var={}
    def V(k):
        if k not in var: var[k]=len(var)
        return var[k]
    for t in T: V(('n',t))
    for q in Q: V(('b',q)); V(('c',q))
    for t in T:
        for q in Q:
            if set(q)<=set(t): V(('h',t,q))
    for t in T:
        if t<comp(t): V(('g',t))
    R=[];lo=[];hi=[]
    def add(cs,l,h):
        r=np.zeros(len(var))
        for k,c in cs: r[var[k]]+=c
        R.append(r);lo.append(l);hi.append(h)
    add([(('n',t),1) for t in T],n3,n3); add([(('b',q),1) for q in Q],n4,n4)
    for i in B:
        add([(('n',t),1) for t in T if i in t]+[(('b',q),1) for q in Q if i not in q],125-sum(a[q] for q in Q if i in q),125-sum(a[q] for q in Q if i in q))
    for t in T:
        add([(('n',t),3),(('g',min(t,comp(t))),-1)]+[(('h',t,q),-1) for q in Q if set(q)<=set(t)],0,0)
    for q in Q:
        add([(('b',q),2),(('c',q),-1)]+[(('h',t,q),-1) for t in T if set(q)<=set(t)],0,0)
        add([(('c',q),1)],4*a[q],4*a[q]); add([(('b',q),1)],L(a[q]),np.inf)
    add([(k,1) for k in var if k[0]=='g'],E33,E33); add([(k,1) for k in var if k[0]=='h'],E34,E34)
    res=milp(np.zeros(len(var)),constraints=LinearConstraint(np.array(R),lo,hi),integrality=np.ones(len(var)),bounds=Bounds(0,np.inf),options={'time_limit':60})
    return res.status, res
PROF={'P1':(6,18,222,327,12,24),'P2':(7,19,220,325,10,28)}
if __name__=="__main__":
    print("L table",[L(a) for a in range(8)])
    for name,prof in PROF.items():
        n2,n4=prof[0],prof[1]; tested=0; feas=0; other=0
        def gen(rem,start,cur):
            if rem==0: yield dict(cur); return
            for qi in range(start,15):
                for c in range(1,rem+1):
                    cur[Q[qi]]=c
                    yield from gen(rem-c,qi+1,cur)
                    del cur[Q[qi]]
        for a in gen(n2,0,{}):
            aa={q:a.get(q,0) for q in Q}
            if sum(L(x) for x in aa.values())>n4: continue
            st,res=feasible(prof,aa); tested+=1
            if st==0: feas+=1; print(name,"FEASIBLE placement",a); break
            elif st!=2: other+=1; print(name,"status",st,a)
        print(name,"placements tested",tested,"feasible",feas,"non-conclusive",other,flush=True)
