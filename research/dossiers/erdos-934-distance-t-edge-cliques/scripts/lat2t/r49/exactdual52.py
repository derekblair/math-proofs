# Round 52 (from exactdual51): exact mu (dump['muq'], Fractions from the source pickles), NO float padding.
# Round 51: exact rational dual by null-space repair of a HiGHS dual (lp41 DUMPLP with PERTURB).
#  1. S = rows with |lambda|>TOL; active columns = live columns with |r|<ATOL.
#  2. Over Q, the active equations r_j = c_j - sum_S lambda_i A_ij = 0 are solved exactly: c_j is 0 on every active
#     column (checked), so lambda lies in the rational null space N of A[S,active]^T. lambda_float is projected onto N
#     (least squares in float), the coordinates rounded to rationals, lambda_exact = N t.
#  3. Everything is then re-checked exactly by dualcert-style weak duality (sign of each multiplier, every reduced cost,
#     implied boxes), with c = -mu_up, mu_up = exact integer on kill-based columns, mu_float*(1+1e-9)+1e-9 elsewhere.
import sys,pickle,numpy as np,scipy.sparse as sp,time
from fractions import Fraction as Fr
D=pickle.load(open(sys.argv[1],'rb')); TOL=1e-12; ATOL=1e-7
M=D['M'];eq,ub,lb=D['eq'],D['ub_'],D['lb_'];n,NV,nL=D['n'],D['NV'],D['nL']
A=sp.vstack([M[eq],M[ub],-M[lb]]).tocsr(); neq=int(eq.sum())
b=np.concatenate([D['lo'][eq],D['hi'][ub],-D['lo'][lb]])
lam=np.concatenate([D['yeq'],D['yub']]); c=D['c']
live=np.array([x!=(0,0) for x in D['xb']]); r=c-A.T@lam
S=np.nonzero(np.abs(lam)>TOL)[0]; act=np.nonzero(live&(np.abs(r)<ATOL))[0]
mu=D['mu']; ST=D['strict']
MUQ=D['muq']
ex=np.zeros(NV,bool); ex[:n]=D['exact'] if 'exact' in D else [bool(ST[j]) and MUQ[j].denominator==1 and MUQ[j]<=0 for j in range(n)]   # r52b: exact = recorded kill (lp41 EXACT)
npad=int((act<n).sum()-ex[act[act<n]].sum()); act=act[(act>=n)|ex[act]]   # padded columns keep >= delta slack, not equated
print('support rows',len(S),'active exact/y cols',len(act),'(padded active dropped:',npad,')',flush=True)
assert np.all(c[act]==0) and np.all(ex[act[act<n]]), 'active column with nonzero/non-exact cost'
B=(A[S][:,act].T).toarray()*2; assert np.all(B==np.round(B)); B=B.astype(object)
# exact RREF over Q (integer-valued input)
t0=time.time(); R=[[Fr(int(v)) for v in row] for row in B if any(row)]
m=len(S); piv=[]; rr=0
rows=R
for col in range(m):
    p=next((i for i in range(rr,len(rows)) if rows[i][col]!=0),None)
    if p is None: continue
    rows[rr],rows[p]=rows[p],rows[rr]; pv=rows[rr][col]; rows[rr]=[v/pv for v in rows[rr]]
    for i in range(len(rows)):
        if i!=rr and rows[i][col]!=0:
            f=rows[i][col]; rows[i]=[a-f*bb for a,bb in zip(rows[i],rows[rr])]
    piv.append(col); rr+=1
    if rr==len(rows): break
rows=rows[:rr]; free=[j for j in range(m) if j not in piv]
print('rank',rr,'nullity',len(free),'%.0fs'%(time.time()-t0),flush=True)
N=[]
for f in free:
    v=[Fr(0)]*m; v[f]=Fr(1)
    for k,pc in enumerate(piv): v[pc]=-rows[k][f]
    N.append(v)
Nf=np.array([[float(x) for x in v] for v in N]).T
t,*_=np.linalg.lstsq(Nf,lam[S],rcond=None)
best=None
for den in [10**3,10**6,10**9,None]:
    tq=[(Fr(float(x)).limit_denominator(den) if den else Fr(float(x))) for x in t]
    le=[sum(tq[k]*N[k][i] for k in range(len(N))) for i in range(m)]
    L={int(S[i]):le[i] for i in range(m)}
    # exact checks
    bad=[i for i,v in L.items() if i>=neq and v>0]
    cu=[Fr(0)]*NV
    for j in range(n): cu[j]=-MUQ[j]
    rq=list(cu); Ac=A.tocoo()
    for a_,j,v in zip(Ac.row,Ac.col,Ac.data):
        if a_ in L and L[a_]: rq[j]-=L[a_]*Fr(float(v))
    u=[0 if not live[j] else (1 if j<n else 6) for j in range(NV)]
    dual=sum(L[i]*Fr(float(b[i])) for i in L); pen=sum(min(Fr(0),rq[j])*u[j] for j in range(NV))
    pad=[j for j in range(n) if live[j] and not ex[j]]; mr=min(rq[j] for j in pad)
    UB=-(dual+pen)
    print('den',den,'sign-bad multipliers',len(bad),'dual part',dual,'penalty',float(pen),'UB',UB,'min padded r',float(mr),flush=True)
    if not bad and UB<=0 and mr>0: best=dict(L=L,UB=UB,minr=mr,den=den); break
pickle.dump(best,open(sys.argv[1]+'.exact','wb'))
if best:   # export per ORIGINAL row k of M: w_k with  mu_j <= (M^T w)_j  (w = -lambda on eq/ub rows, +lambda on lb rows)
    import json,hashlib
    rows_eq=np.nonzero(eq)[0]; rows_ub=np.nonzero(ub)[0]; rows_lb=np.nonzero(lb)[0]; nub=len(rows_ub)
    W={}
    for a_,v in best['L'].items():
        if not v: continue
        k=int(rows_eq[a_]) if a_<neq else (int(rows_ub[a_-neq]) if a_<neq+nub else int(rows_lb[a_-neq-nub]))
        W[k]=W.get(k,Fr(0))+(-v if a_<neq+nub else v)
    sha=hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest()
    json.dump(dict(dump=sys.argv[1],dump_sha256=sha,claim='mu.pi <= 0 for every feasible point; non-exact live columns have slack >= gamma',
                   gamma=str(best['minr']),w={str(k):str(v) for k,v in sorted(W.items()) if v}),open(sys.argv[2],'w'),indent=0)
    print('wrote',sys.argv[2],len(W),'row multipliers; dump sha256',sha)
print('RESULT', 'EXACT max sum pi mu_up <= %s ; padded-column reduced cost >= %s'%(best['UB'],float(best['minr'])) if best else 'no exact certificate')
