# Exact Farkas certificates for the LP relaxation of core_exact.py, for every V2 placement (P1, P2).
# System: A_eq x = b_eq, A_ub x <= c (the KST rows written as -b_Q <= -L), x >= 0.
# A certificate (y free, z >= 0) has A_eq^T y + A_ub^T z >= 0 and b_eq.y + c.z < 0, all checked in exact rationals.
import itertools, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import core_exact as C
B,T,Q,comp=C.B,C.T,C.Q,C.comp
def system(prof,a):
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
    Eq=[];be=[];Ub=[];bu=[]
    def row(cs):
        r=[0]*len(var)
        for k,c in cs: r[var[k]]+=c
        return r
    def eq(cs,v): Eq.append(row(cs)); be.append(v)
    eq([(('n',t),1) for t in T],n3); eq([(('b',q),1) for q in Q],n4)
    for i in B: eq([(('n',t),1) for t in T if i in t]+[(('b',q),1) for q in Q if i not in q],125-sum(a[q] for q in Q if i in q))
    for t in T: eq([(('n',t),3),(('g',min(t,comp(t))),-1)]+[(('h',t,q),-1) for q in Q if set(q)<=set(t)],0)
    for q in Q:
        eq([(('b',q),2),(('c',q),-1)]+[(('h',t,q),-1) for t in T if set(q)<=set(t)],0); eq([(('c',q),1)],4*a[q])
        Ub.append(row([(('b',q),-1)])); bu.append(-C.L(a[q]))
    eq([(k,1) for k in var if k[0]=='g'],E33); eq([(k,1) for k in var if k[0]=='h'],E34)
    return np.array(Eq,dtype=float),np.array(be,dtype=float),np.array(Ub,dtype=float),np.array(bu,dtype=float),Eq,be,Ub,bu
def certify(prof,a):
    Ae,be,Au,bu,Eq,beq,Ub,bub=system(prof,a); me,mu=len(be),len(bu)
    # variables (y, z): minimise be.y + bu.z subject to -(Ae^T y + Au^T z) <= 0, -1 <= y <= 1, 0 <= z <= 1
    Aub=-np.hstack([Ae.T,Au.T]); res=linprog(np.concatenate([be,bu]),A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),
        bounds=[(-1,1)]*me+[(0,1)]*mu,method='highs')
    if res.status!=0 or res.fun>=-1e-9: return False
    for den in (1000,10000,100000):
        y=[Fr(v).limit_denominator(den) for v in res.x[:me]]; z=[max(Fr(0),Fr(v).limit_denominator(den)) for v in res.x[me:]]
        ok=all(sum(Eq[r][j]*y[r] for r in range(me))+sum(Ub[r][j]*z[r] for r in range(mu))>=0 for j in range(len(Eq[0])))
        val=sum(beq[r]*y[r] for r in range(me))+sum(bub[r]*z[r] for r in range(mu))
        if ok and val<0: return True
    return False
if __name__=="__main__":
    for name,prof in C.PROF.items():
        n2,n4=prof[0],prof[1]; good=bad=0
        def gen(rem,start,cur):
            if rem==0: yield dict(cur); return
            for qi in range(start,15):
                for c in range(1,rem+1):
                    cur[Q[qi]]=c; yield from gen(rem-c,qi+1,cur); del cur[Q[qi]]
        for a in gen(n2,0,{}):
            aa={q:a.get(q,0) for q in Q}
            if sum(C.L(x) for x in aa.values())>n4: continue
            if certify(prof,aa): good+=1
            else: bad+=1; print(name,"no exact certificate for",a,flush=True)
        print(name,"exact Farkas certificates:",good,"missing:",bad,flush=True)
