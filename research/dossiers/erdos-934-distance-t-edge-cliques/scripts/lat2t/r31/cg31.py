# Round 31: column-generation driver for gen31 (LP mode, V2 placements enumerated up to S6, cp = 0 so there are no anchors).
import itertools, numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, coo_matrix
import gen31
B=range(6)
def pattern_data(subs,Tb):
    sj0=[S for S in subs if 0 in S]; P=[];W=[]
    for pat in itertools.combinations_with_replacement(range(len(sj0)),5):
        Ss=[sj0[t] for t in pat]; c=[sum(1 for S in Ss if i in S) for i in B]
        wt=sum(max(0,len(S)-1-c[i])/len(S) for S in Ss for i in B if i not in S)
        if wt<=Tb+1e-9: P.append(pat); W.append(wt)
    M=np.zeros((len(P),len(sj0)))
    for t,pat in enumerate(P):
        for s in pat: M[t,s]+=1
    return sj0,M,np.array(W)
def sigma(j,S): return frozenset((j if x==0 else (0 if x==j else x)) for x in S)
def lp_case(p,a,extra=0,maxit=200,verbose=False):
    var,A,lo,hi,ub,META=gen31.build(p,{q:a.get(q,0) for q in gen31.Q},(),extra)
    lo=np.array(lo,float); hi=np.array(hi,float); m,n0=A.shape
    sj0,M,W=pattern_data(META['subs'],META['Tb'])
    # row layout: eq rows (lo == hi), ub rows (hi finite), lb rows (lo finite, written as -row <= -lo)
    eq=[r for r in range(m) if np.isfinite(lo[r]) and lo[r]==hi[r]]
    ubr=[r for r in range(m) if np.isfinite(hi[r]) and not (np.isfinite(lo[r]) and lo[r]==hi[r])]
    lbr=[r for r in range(m) if np.isfinite(lo[r]) and not (lo[r]==hi[r])]
    eqpos={r:t for t,r in enumerate(eq)}; ubpos={r:t for t,r in enumerate(ubr)}
    Aeq0=A[eq]; Aub0=vstack([A[ubr],-A[lbr]]).tocsr(); beq=hi[eq]; bub=np.concatenate([hi[ubr],-lo[lbr]])
    ne,nu=len(eq),Aub0.shape[0]
    # artificials: eq rows get s+ and s-, ub rows get s
    Aeq_art=hstack([csr_matrix(np.eye(ne)),-csr_matrix(np.eye(ne)),csr_matrix((ne,nu))])
    Aub_art=hstack([csr_matrix((nu,2*ne)),-csr_matrix(np.eye(nu))])
    cols=[]   # active pattern columns: (j, t)
    def pcol(j,t):
        e=np.zeros(ne); u=np.zeros(nu)
        for s,S in enumerate(sj0):
            if M[t,s]: e[eqpos[META[('Y1',j,sigma(j,S))]]]+=M[t,s]
        e[eqpos[META[('Y2',j)]]]+=1
        u[ubpos[META['B']]]+=W[t]
        return e,u
    # precompute, per branch, the Y1 row index for each base support
    Y1idx={j:np.array([eqpos[META[('Y1',j,sigma(j,S))]] for S in sj0]) for j in B}
    bounds=[(0,None if not np.isfinite(x) else x) for x in ub]+[(0,None)]*(2*ne+nu)
    for it in range(maxit):
        if cols:
            E=np.array([pcol(j,t)[0] for j,t in cols]).T; U=np.array([pcol(j,t)[1] for j,t in cols]).T
            Aeq=hstack([Aeq0,Aeq_art,csr_matrix(E)]); Aub=hstack([Aub0,Aub_art,csr_matrix(U)])
        else: Aeq=hstack([Aeq0,Aeq_art]); Aub=hstack([Aub0,Aub_art])
        c=np.concatenate([np.zeros(n0),np.ones(2*ne+nu),np.zeros(len(cols))])
        res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bounds+[(0,25)]*len(cols),method='highs')
        if res.status!=0: return 'lperr',it
        lam=res.eqlin.marginals; mu=res.ineqlin.marginals
        # pricing: rc = 0 - (lam_Y1 . M + lam_Y2 + mu_B * W)
        new=[]; minrc=0
        muB=mu[ubpos[META['B']]]
        for j in B:
            rc=-(M@lam[Y1idx[j]]+lam[eqpos[META[('Y2',j)]]]+muB*W)
            order=np.argsort(rc)[:300]
            for t in order:
                if rc[t]<-1e-9 and (j,int(t)) not in cols: new.append((j,int(t)))
            minrc=min(minrc,rc.min())
        if verbose: print("  it",it,"phase1 %.6f"%res.fun,"cols",len(cols),"minrc %.3g"%minrc,flush=True)
        if res.fun<1e-7: return 'feasible',it
        if not new: return 'infeasible',it
        cols+=new
    return 'maxit',maxit
def test(p,extra=0,verbose=False):
    n=0
    for a,anc in gen31.configs(p):
        st,it=lp_case(p,a,extra,verbose=verbose); n+=1
        if st!='infeasible': return st,a,n
    return 'killed',None,n
