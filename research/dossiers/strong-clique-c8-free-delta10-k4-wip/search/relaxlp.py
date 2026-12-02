# CP-SAT proto -> LP relaxation (big-M for enforcement), feasibility via HiGHS. native, Neon review pending.
import sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from ortools.sat import cp_model_pb2
def load(path):
    p=cp_model_pb2.CpModelProto(); p.ParseFromString(open(path,'rb').read()); return p
def build(p, fix=None):
    n=len(p.variables); lb=[list(v.domain)[0] for v in p.variables]; ub=[list(v.domain)[-1] for v in p.variables]
    if fix:
        for i,val in fix.items(): lb[i]=ub[i]=val
    rows=[];rhs=[]
    def addle(terms,b):  # sum c*x <= b, terms list of (i,c)
        rows.append(terms); rhs.append(b)
    def litterm(r):  # literal r as (i,c,const): value = const + c*x_i
        return (r,1,0) if r>=0 else (-r-1,-1,1)
    BIG=2**62
    for ct in p.constraints:
        k=ct.WhichOneof('constraint')
        enf=[litterm(e) for e in ct.enforcement_literal]
        # penalty M*sum(1-e): (1-e) = 1 - const - c*x
        def withenf(terms,b,M):
            t=list(terms); bb=b
            for (i,c,const) in enf:
                # + M*(1 - (const + c x)) on RHS  => LHS + M*c*x <= b + M*(1-const)
                t.append((i,M*c)); bb+=M*(1-const)
            addle(t,bb)
        if k=='bool_or' or k=='bool_and':
            lits=[litterm(r) for r in (ct.bool_or.literals if k=='bool_or' else ct.bool_and.literals)]
            if k=='bool_or':  # sum lit >= 1  ->  -sum(c x) <= sum(const) - 1 ; M=1
                withenf([(i,-c) for i,c,_ in lits], sum(cn for _,_,cn in lits)-1, 1)
            else:
                for i,c,cn in lits: withenf([(i,-c)], cn-1, 1)
        elif k=='linear':
            terms=[]
            for v,c in zip(ct.linear.vars,ct.linear.coeffs):
                if v>=0: terms.append((v,c))
                else: terms.append((-v-1,-c))
            d=list(ct.linear.domain); L,U=d[0],d[-1]
            mx=sum(c*(ub[i] if c>0 else lb[i]) for i,c in terms); mn=sum(c*(lb[i] if c>0 else ub[i]) for i,c in terms)
            if U<BIG and mx>U: withenf(terms,U,mx-U)
            if L>-BIG and mn<L: withenf([(i,-c) for i,c in terms],-L,L-mn)
    r=[];cidx=[];v=[]
    for j,t in enumerate(rows):
        for i,c in t: r.append(j);cidx.append(i);v.append(c)
    A=coo_matrix((v,(r,cidx)),shape=(len(rows),n)).tocsr()
    return A,np.array(rhs,float),list(zip(lb,ub))
def feasible(p,fix=None):
    A,b,bnd=build(p,fix)
    res=linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=b,bounds=bnd,method='highs')
    return res.status, A.shape
if __name__=='__main__':
    p=load(sys.argv[1]); print(feasible(p))
