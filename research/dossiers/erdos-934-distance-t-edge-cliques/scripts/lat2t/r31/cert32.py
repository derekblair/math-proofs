# Round 32: export and exactly check Farkas certificates for cg31 LP kills.
# For each V2 placement: rerun cg31 Phase 1, take the HiGHS duals (lam for = rows, mu <= 0 for <= rows), round them to rationals,
# and check EXACTLY (Python Fractions/ints) over ALL pattern columns (not only the generated ones):
#   h = Aeq^T lam + Aub^T mu (every column, base and pattern),  val = lam.b + mu.c - sum_{h_j>0} h_j u_j  > 0,
#   and h_j <= 0 for every column with u_j = +inf.
# For any feasible x (0<=x<=u, Aeq x=b, Aub x<=c, mu<=0) we have h.x >= lam.b+mu.c, while h.x <= sum_{h_j>0} h_j u_j. So val > 0 is a contradiction.
# Pattern columns have u = 25 (implied by (Y2): sum_pat q + a_j = 25, a_j >= 0). Patterns with exact wt > T are absent, because the IP
# forces q = 0 for them (see below) (wt*q <= T with q >= 1 is impossible). So the certificate refutes the IP via an IP-valid restriction of its LP.
import itertools, json, sys, os, pickle, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack
import gen31, cg31
# Round 33 addition: implied finite upper bounds, used only where the model has u = inf. Each one follows from rows of the model:
#   n_c <= count of its type (type-count row); e(c,c') <= 6 * count of type(c) (an N4 edge set out of the class, degree <= 6);
#   a_j <= 25 (Y2); u_{j,S} <= 125 (sum_S u <= 5 a_j <= 125).
def implied_ub(k,p):
    types=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    types=[(t,c) for t,c in types if c]
    if k[0]=='a': return 25
    if k[0]=='u': return 125
    if k[0] in ('n','e'):
        # only the type index is needed: rebuild cls the same way as gen31 (cp = 0, so there are no anchors)
        cls=[(ti,t) for ti,(t,c) in enumerate(types) for S,f in gen31.fvecs(t[0],t[2])]
        c=types[cls[k[1]][0]][1]
        return c if k[0]=='n' else 6*c
    return None
B=range(6)
def exact_patterns(subs,Tb):
    sj0=[S for S in subs if 0 in S]; P=[]; W=[]
    for pat in itertools.combinations_with_replacement(range(len(sj0)),5):
        Ss=[sj0[t] for t in pat]; c=[sum(1 for S in Ss if i in S) for i in B]
        wt=sum((Fr(max(0,len(S)-1-c[i]),len(S)) for S in Ss for i in B if i not in S),Fr(0))
        if wt<=Tb: P.append(pat); W.append(wt)
    M=np.zeros((len(P),len(sj0)),dtype=np.int64)
    for t,pat in enumerate(P):
        for s in pat: M[t,s]+=1
    return sj0,M,W
def fr(x):
    f=Fr(x).limit_denominator(1000); assert float(f)==float(x),x; return f
def certify(p,a,extra=0,dens=(60,720,5040,10**6)):
    var,A,lo,hi,ub,META=gen31.build(p,{q:a.get(q,0) for q in gen31.Q},(),extra)
    lo=np.array(lo,float); hi=np.array(hi,float); m,n0=A.shape
    eq=[r for r in range(m) if np.isfinite(lo[r]) and lo[r]==hi[r]]
    ubr=[r for r in range(m) if np.isfinite(hi[r]) and not (np.isfinite(lo[r]) and lo[r]==hi[r])]
    lbr=[r for r in range(m) if np.isfinite(lo[r]) and not (lo[r]==hi[r])]
    eqpos={r:t for t,r in enumerate(eq)}; ubpos={r:t for t,r in enumerate(ubr)}
    # duals from cg31 (instrumented re-run)
    st,lam,mu=lp_duals(p,a,extra)
    if st!='infeasible': return st,None
    Ac=A.tocsr(); inv={v:k for k,v in var.items()}
    beq=[fr(hi[r]) for r in eq]; bub=[fr(hi[r]) for r in ubr]+[fr(-lo[r]) for r in lbr]
    sj0,M,W=exact_patterns(META['subs'],Fr(META['Tb']).limit_denominator(1000))
    Y1idx={j:[eqpos[META[('Y1',j,cg31.sigma(j,S))]] for S in sj0] for j in B}
    for D in dens:
        L=[Fr(round(x*D),D) for x in lam]; U=[min(Fr(0),Fr(round(x*D),D)) for x in mu]
        # base columns
        h=[Fr(0)]*n0
        for t,r in enumerate(eq):
            if L[t]:
                for k in range(Ac.indptr[r],Ac.indptr[r+1]): h[Ac.indices[k]]+=L[t]*fr(Ac.data[k])
        for t,r in enumerate(ubr):
            if U[t]:
                for k in range(Ac.indptr[r],Ac.indptr[r+1]): h[Ac.indices[k]]+=U[t]*fr(Ac.data[k])
        for t,r in enumerate(lbr):
            u=U[len(ubr)+t]
            if u:
                for k in range(Ac.indptr[r],Ac.indptr[r+1]): h[Ac.indices[k]]-=u*fr(Ac.data[k])
        val=sum((L[t]*beq[t] for t in range(len(eq))),Fr(0))+sum((U[t]*bub[t] for t in range(len(bub))),Fr(0))
        bad=False
        for j in range(n0):
            if h[j]>0:
                if np.isfinite(ub[j]): val-=h[j]*fr(ub[j])
                else:
                    iu=implied_ub(inv[j],p)
                    if iu is None: bad=True; break
                    val-=h[j]*iu
        if bad: continue
        # pattern columns, exact integer arithmetic with denominator 60*D
        muB=U[ubpos[META['B']]]; W60=np.array([int(w*60) for w in W],dtype=object); assert all(Fr(int(w*60),60)==w for w in W)
        for j in B:
            l1=np.array([int(L[i]*D) for i in Y1idx[j]],dtype=np.int64); l2=int(L[eqpos[META[('Y2',j)]]]*D)
            hj=(60*(M@l1+l2)).astype(object)+int(muB*D)*W60          # = 60*D*h
            pos=hj[hj>0]; val-=Fr(int(sum(pos))*25,60*D)
        if val>0: return 'certified',{'D':D,'val':str(val),'lam':[str(x) for x in L],'mu':[str(x) for x in U],'npat_per_branch':len(W)}
    return 'cert-failed',None
def lp_duals(p,a,extra):
    # same as cg31.lp_case but returns the final duals
    import types
    out={}
    orig=cg31.linprog
    def lp(*args,**kw):
        r=orig(*args,**kw); out['r']=r; return r
    cg31.linprog=lp
    try: st,it=cg31.lp_case(p,a,extra)
    finally: cg31.linprog=orig
    r=out['r']; return st,r.eqlin.marginals,r.ineqlin.marginals
if __name__=='__main__':
    sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    target=sys.argv[1]   # substring of the type tuple
    E=int(sys.argv[2]) if len(sys.argv)>2 else 0
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==0 and KP[k]['e']==E and target in str(k)]
    assert len(sel)==1,len(sel); p=sel[0]
    os.makedirs('certs32',exist_ok=True); res=[]
    only=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else None
    for n,(a,anc) in enumerate(gen31.configs(p)):
        if only is not None and n not in only: continue
        st,c=certify(p,a,42 if E else 0)
        res.append(st); print(n,st,c and c['D'],c and float(Fr(c['val'])),flush=True)
        if c: json.dump({'profile':str(key(p)),'placement':{str(k):v for k,v in a.items()},**c},open('certs32/%s_%03d.json'%(target.replace(' ','').replace('(','').replace(')','').replace(',','_')[:40],n),'w'))
    print('SUMMARY',target,{s:res.count(s) for s in set(res)})
