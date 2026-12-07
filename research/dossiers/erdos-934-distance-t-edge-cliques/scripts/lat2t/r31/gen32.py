# Round 32: gen32 = exact-pattern class LP for cp = e = 0 roots (a sound relaxation, per root). There is no averaging and no
# untidy y: every y in N3 gets an exact pattern.
# Facts used (all proved): cp = e = 0 means every y in N3 has one parent and exactly 5 N4-neighbours, and |N3 cap branch j| = 25.
#   A vertex x in N4 with support S and geodesic vector f has exactly f(i) N3-neighbours in branch i.
#   (star') [agy ANSWER_29, verified 29.2]: F_i(y) + D_i(x) >= m_x - 1 for x in N(y) cap N4 and i not in S(x) (beta = 0),
#           with F_i(y) = sum_{x'' in N(y) cap N4} f_{x''}(i) and D_i(x) = sum_{x' in N(x) cap N4} delta_{x'}(i), delta = (f - 1)^+.
#   D-supply per branch i: sum_x D_i(x) = sum_{x'} (6 - m_{x'}) delta_{x'}(i), since each x' has 6 - m_{x'} N4-neighbours.
#           Only the part with i not in S(x) is tracked, so it is an inequality <=. Also sum_i D_i(x) <= 6 - m_x.
# Variables:
#   n[c] counts classes c = (type, S, f, D), with D the vector of D_i(x) for i not in S, capped at m - 1
#           (capping is valid because larger D is never needed).
#   q[j,pat] counts y in branch j by the multiset of the classes of their 5 N4-neighbours (patterns valid under (star')).
# Rows:
#   (T)  sum over (S,f,D) of n = count of each type.
#   (L)  for each branch j and class c with j in S_c: sum_pat q mult_c(pat) = n_c f_c(j).
#   (Q)  sum_pat q[j,pat] = 25.
#   (Bi) for each branch i: sum_c n_c D_c(i) <= sum_c n_c (6 - m_c) delta_c(i).
# Patterns are priced by a MIP (HiGHS), so no full enumeration is needed. Phase 1 uses artificials, and a positive optimum
# after exact pricing (pricing MIP optimum >= 0) means the LP, and hence the IP, is infeasible.
import itertools, numpy as np, sys, time
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, hstack
B=range(6); FMAX=3
def dvecs(nb,cap_each,cap_sum):
    return [d for d in itertools.product(range(cap_each+1),repeat=nb) if sum(d)<=cap_sum]
def classes(p):
    types=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    C=[]
    # clique rule: an N4-neighbour x' of x has |S(x)|+|S(x')| >= 6. So D(x) can be > 0 only if some non-clean type has k' >= 6-k.
    # Example: a (2,3,3) or (2,2,2) vertex has D = 0 when there is no non-clean type with k' >= 4.
    nck=[t[0] for t,cnt in types if cnt and t[0]!=t[2]]
    for ti,(t,cnt) in enumerate(types):
        if cnt==0: continue
        k,m,w,mode=t; assert mode==0
        for S in itertools.combinations(B,k):
            for f in itertools.product(range(1,FMAX+1),repeat=k):
                if sum(f)!=w: continue
                miss=[i for i in B if i not in S]
                for D in dvecs(len(miss),max(0,m-1),(6-m) if any(kk>=6-k for kk in nck) else 0):
                    C.append(dict(ti=ti,t=t,S=S,f=dict(zip(S,f)),D=dict(zip(miss,D)),m=m))
    return types,C
def build(p):
    types,C=classes(p); nc=len(C)
    rows=[]; rhs=[]; kind=[]   # kind 'eq' or 'ub'; rows over n-variables; pattern columns are added separately
    META={}
    for ti,(t,cnt) in enumerate(types):
        if cnt==0: continue
        rows.append({c:1 for c in range(nc) if C[c]['ti']==ti}); rhs.append(cnt); kind.append('eq')
    for j in B:
        for c in range(nc):
            if j in C[c]['S']:
                META[('L',j,c)]=len(rows); rows.append({c:-C[c]['f'][j]}); rhs.append(0); kind.append('eq')
        META[('Q',j)]=len(rows); rows.append({}); rhs.append(25); kind.append('eq')
    for i in B:
        r={}
        for c in range(nc):
            v=C[c]['D'].get(i,0)-(6-C[c]['m'])*max(0,C[c]['f'].get(i,0)-1)
            if v: r[c]=v
        rows.append(r); rhs.append(0); kind.append('ub')
    return types,C,rows,rhs,kind,META
def price(j,C,lamL,lamQ,maxcols=5):
    # min -(sum_c z_c lamL[c] + lamQ) over valid 5-multisets of classes containing j
    cand=[c for c in range(len(C)) if j in C[c]['S']]; K=len(cand)
    # vars: z (K ints 0..5), w (K binaries)
    A=[];lo=[];hi=[]
    A.append(np.concatenate([np.ones(K),np.zeros(K)])); lo.append(5); hi.append(5)
    for a,c in enumerate(cand):
        r=np.zeros(2*K); r[a]=1; r[K+a]=-5; A.append(r); lo.append(-np.inf); hi.append(0)   # z <= 5 w
        r=np.zeros(2*K); r[a]=1; r[K+a]=-1; A.append(r); lo.append(0); hi.append(np.inf)    # w <= z
    fv={i:np.array([C[c]['f'].get(i,0) for c in cand],float) for i in B}
    for a,c in enumerate(cand):
        for i,d in C[c]['D'].items():
            need=C[c]['m']-1-d
            if need>0:
                r=np.concatenate([fv[i],np.zeros(K)]); r[K+a]-=need; A.append(r); lo.append(0); hi.append(np.inf)
    obj=np.concatenate([-np.array([lamL.get(c,0) for c in cand]),np.zeros(K)])
    res=milp(obj,constraints=LinearConstraint(np.array(A),lo,hi),integrality=np.ones(2*K),bounds=Bounds(np.zeros(2*K),np.concatenate([5*np.ones(K),np.ones(K)])),options={'time_limit':120})
    if res.x is None: return None,[]
    z=np.round(res.x[:K]).astype(int); pat=tuple(sorted(sum(([cand[a]]*z[a] for a in range(K) if z[a]),[])))
    return res.fun-lamQ,[pat]
def lp(p,maxit=400,verbose=False):
    types,C,rows,rhs,kind,META=build(p); nc=len(C); nr=len(rows)
    eq=[r for r in range(nr) if kind[r]=='eq']; ub=[r for r in range(nr) if kind[r]=='ub']
    ep={r:t for t,r in enumerate(eq)}; upn={r:t for t,r in enumerate(ub)}
    def mat(rs):
        d=[];ri=[];ci=[]
        for t,r in enumerate(rs):
            for c,v in rows[r].items(): d.append(v); ri.append(t); ci.append(c)
        return csr_matrix((d,(ri,ci)),shape=(len(rs),nc))
    Aeq0=mat(eq); Aub0=mat(ub); ne=len(eq); nu=len(ub)
    beq=np.array([rhs[r] for r in eq],float); bub=np.array([rhs[r] for r in ub],float)
    cols=[]
    for it in range(maxit):
        E=np.zeros((ne,len(cols)))
        for t,(j,pat) in enumerate(cols):
            for c in pat: E[ep[META[('L',j,c)]],t]+=1
            E[ep[META[('Q',j)]],t]+=1
        Aeq=hstack([Aeq0,csr_matrix(np.eye(ne)),-csr_matrix(np.eye(ne)),csr_matrix(E)])
        Aub=hstack([Aub0,csr_matrix((nu,2*ne)),csr_matrix((nu,len(cols)))])
        cost=np.concatenate([np.zeros(nc),np.ones(2*ne),np.zeros(len(cols))])
        res=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*(nc+2*ne)+[(0,25)]*len(cols),method='highs')
        if res.status!=0: return 'lperr',it,None
        lam=res.eqlin.marginals; mu=res.ineqlin.marginals
        # reduced cost of n_c is handled by the LP itself (all n columns are present); price the patterns
        new=[];minrc=0
        for j in B:
            lamL={c:lam[ep[META[('L',j,c)]]] for c in range(nc) if ('L',j,c) in META}
            rc,pats=price(j,C,lamL,lam[ep[META[('Q',j)]]])
            if rc is None: continue
            minrc=min(minrc,rc)
            for pat in pats:
                if rc<-1e-7 and (j,pat) not in cols: new.append((j,pat))
        if verbose: print('  it',it,'phase1 %.6f'%res.fun,'cols',len(cols),'minrc %.3g'%minrc,flush=True)
        if res.fun<1e-7: return 'feasible',it,res
        if not new: return 'infeasible',it,res
        cols+=new
    return 'maxit',maxit,None
if __name__=='__main__':
    import pickle; sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
    if '-233' in sys.argv: sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time(); st,it,_=lp(p,verbose='-v' in sys.argv)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
