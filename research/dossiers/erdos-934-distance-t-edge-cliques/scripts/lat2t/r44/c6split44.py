# Round 44: exact neighbour-c6 multiset per root (Lemma 44.2), exploratory feasibility via HiGHS MILP on vmodel37 (R43=2).
# For a root v with e(v)=0, every 6-cycle through u_i avoiding v is u_i-z-a-b-c-z' (z,z' in B_i, a,c children in N3(v)) with
# b in N4(v) [a pair of geodesics of b through u_i: C(f_b(i),2) of them] or b in N2(v) [two p=2 vertices with the same branch
# pair sharing their other parent: only if h=2, at most one branch]. Hence
#     c6(u_i) = cyc_v(i) + sum_x C(f_x(i),2) + s_i,   s_i in {0,1}, s_i = 0 unless cp2=2, h=2, i in A;  sum s_i <= 1,
# with cyc_v(i) = sum_{p>=2 y: i in A(y)} (p(y)-1). The multiset {c6(u_i)} is what the pair LP's neighbour labels must match.
import os, sys, itertools, pickle, json
os.environ.setdefault('R43','2')
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','r37')); sys.path.insert(0,os.path.join(H,'..','r43'))
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
from vmodel37 import model, anchor_reps
import t43
from math import comb
def feasible_multisets(i,rep):
    p=t43.prof(i); assert p['e']==0 and p['cp3']==0
    keys,rows,ub,cls=model(p,rep); nv=len(keys)
    h=len(set(rep[0])&set(rep[1])) if p['cp2']==2 else -1
    cyc=[sum(1 for a in rep if i_ in a) for i_ in range(6)]
    # extra vars: t[i,k] (24), s[i] (6)
    T=lambda i_,k: nv+4*i_+k; S=lambda i_: nv+24+i_; N=nv+30
    R=[];lo=[];hi=[]
    for nm,co,l,hh in rows:
        R.append(co); lo.append(-np.inf if l is None else l); hi.append(np.inf if hh is None else hh)
    for i_ in range(6):
        R.append({T(i_,k):1 for k in range(4)}); lo.append(1); hi.append(1)
        co={T(i_,k):k for k in range(1,4)}; co[S(i_)]=-1
        for ci,cl in enumerate(cls):
            if i_ in cl[2]:
                c=comb(cl[3][cl[2].index(i_)],2)
                if c: co[ci]=co.get(ci,0)-c          # n-variables are the first len(cls) keys
        R.append(co); lo.append(cyc[i_]); hi.append(cyc[i_])
    R.append({S(i_):1 for i_ in range(6)}); lo.append(0); hi.append(1)
    ubx=list(ub)+[1]*24+[ (1 if (h==2 and i_ in rep[0]) else 0) for i_ in range(6)]
    assert all(keys[ci]==('n',ci) for ci in range(len(cls)))
    base=len(R); out=[]
    for M in itertools.product(range(7),repeat=4):
        if sum(M)!=6: continue
        RR=R+[{T(i_,k):1 for i_ in range(6)} for k in range(4)]; LL=lo+list(M); HH=hi+list(M)
        A=sp.lil_matrix((len(RR),N))
        for r,co in enumerate(RR):
            for j,v in co.items(): A[r,j]=v
        res=milp(np.zeros(N),constraints=LinearConstraint(A.tocsr(),LL,HH),integrality=np.ones(N),bounds=Bounds(0,ubx),options=dict(time_limit=60))
        if res.status!=2: out.append((M,res.status))
    return h,out
if __name__=="__main__":
    for i in [int(a) for a in sys.argv[1].split(',')]:
        reps,_=anchor_reps(t43.P[i]['cp2'])
        for rep in reps:
            h,out=feasible_multisets(i,rep); print(i,rep,'h',h,'feasible (#c6=0,1,2,3 nbrs):',out,flush=True)
