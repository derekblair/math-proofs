# Round 28: exact branch-and-bound certificates for IP-only kills.
# System: lo <= A x <= hi, lb <= x <= ub, x integer. Depth-first B&B on LP relaxations (HiGHS). At every pruned leaf we
# store and check an exact rational Farkas certificate for the leaf LP: multipliers z >= 0 on the rows
#   A x <= hi, -A x <= -lo, x_j <= ub_j, -x_j <= -lb_j  (finite entries only),
# with (sum z_r M_r)_j = 0 for every column j, and sum z_r d_r < 0. Bound rows absorb rounding error exactly.
# The leaves cover the root box: each branch splits x_j <= floor(v) | x_j >= floor(v) + 1.
import sys, numpy as np, json, time
from fractions import Fraction as Fr
from scipy.optimize import linprog
def leaf_cert(A,lo,hi,lb,ub):
    m,n=A.shape
    rows=[];d=[]
    for r in range(m):
        if np.isfinite(hi[r]): rows.append(('A',r,1)); d.append(hi[r])
        if np.isfinite(lo[r]): rows.append(('A',r,-1)); d.append(-lo[r])
    # Dual: find z >= 0 with M^T z = 0 (on the A rows plus bound rows) and d.z <= -1. Bound rows are handled as slack.
    # Solve: min d.z subject to sum_r z_r s_r A_r + zu - zl = 0, z, zu, zl >= 0, d.z + ub.zu - lb.zl <= -1.
    S=np.array([s for (_,r,s) in rows]); R=np.array([r for (_,r,s) in rows])
    MA=(A[R,:]*S[:,None]).T          # n x |rows|
    fin_u=np.isfinite(ub)
    Mu=np.eye(n)[:,fin_u]; Ml=-np.eye(n)
    Aeq=np.hstack([MA,Mu,Ml]); beq=np.zeros(n)
    cvec=np.concatenate([np.array(d),ub[fin_u],-lb])
    res=linprog(cvec,A_eq=Aeq,b_eq=beq,bounds=(0,1),method='highs')   # normalised cone: 0 <= z <= 1
    if res.status!=0 or res.fun>=-1e-9: return None
    k1=len(rows); k2=int(fin_u.sum())
    for den in (10**4,10**6,10**8):
        z=[Fr(v).limit_denominator(den) for v in res.x[:k1]]; z=[max(Fr(0),v) for v in z]
        # exact column sums from the A rows; then repair each column with its bound rows
        col=[Fr(0)]*n
        for t,(_,r,s) in enumerate(rows):
            if z[t]:
                for j in np.nonzero(A[r])[0]: col[j]+=z[t]*s*Fr(A[r][j]).limit_denominator(10**9)
        val=sum(z[t]*Fr(d[t]).limit_denominator(10**9) for t in range(k1))
        ok=True; zu={}; zl={}
        for j in range(n):
            if col[j]>0: zl[j]=col[j]; val-=col[j]*Fr(lb[j]).limit_denominator(10**9)     # -x_j <= -lb_j row with weight col_j
            elif col[j]<0:
                if not np.isfinite(ub[j]): ok=False; break
                zu[j]=-col[j]; val+=(-col[j])*Fr(ub[j]).limit_denominator(10**9)
        if ok and val<0:
            return dict(z={str(t):str(z[t]) for t in range(k1) if z[t]},zu={str(j):str(v) for j,v in zu.items()},zl={str(j):str(v) for j,v in zl.items()},val=str(val))
    return None
def bb(A,lo,hi,lb,ub,integ,maxnodes=20000,prio=None):
    stack=[(lb.copy(),ub.copy(),0)]; leaves=0; nodes=0; certs=0
    while stack:
        L,U,dep=stack.pop(); nodes+=1
        if nodes>maxnodes: return ('limit',nodes,certs)
        if np.any(L>U): continue   # empty box: cannot occur from the split rule, but guard it
        res=linprog(np.zeros(A.shape[1]),A_ub=np.vstack([A[np.isfinite(hi)],-A[np.isfinite(lo)]]),b_ub=np.concatenate([hi[np.isfinite(hi)],-lo[np.isfinite(lo)]]),bounds=list(zip(L,[None if not np.isfinite(u) else u for u in U])),method='highs')
        if res.status==2:
            c=leaf_cert(A,lo,hi,L,U)
            if c is None: return ('nocert',nodes,certs)
            certs+=1; continue
        if res.status!=0: return ('lperr',nodes,certs)
        x=res.x; frac=[(abs(x[j]-round(x[j])),j) for j in range(len(x)) if integ[j] and abs(x[j]-round(x[j]))>1e-6]
        if not frac: return ('feasible',nodes,certs)
        if prio is not None:
            best=min(prio[j] for _,j in frac); frac=[(fr,j) for fr,j in frac if prio[j]==best]
        _,j=max(frac); f=np.floor(x[j])
        U1=U.copy(); U1[j]=f; L2=L.copy(); L2[j]=f+1
        stack.append((L2,U,dep+1)); stack.append((L,U1,dep+1))
    return ('killed',nodes,certs)
