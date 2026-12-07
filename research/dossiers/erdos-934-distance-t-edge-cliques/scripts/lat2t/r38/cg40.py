# Round 40: stabilised column generation for the (c6,e,n4,n1) pair LP of cg39 (same setup, same local polytopes Y_p).
# LP:  max sum_c lam_c Mub_c   s.t.  Ad' lam = 0 (duality), sum lam = 1, S lam = 0 (ALL label-pair symmetry rows),
#      AG lam >= 0 (aggregated 7-loc/6-loc/3B/S3), lam >= 0, columns c = (profile j, y in Y_p).
# TRUE BOUND (Lagrangian, valid for ANY u (free) and v >= 0, using sum lam = 1 as the convexity row):
#      LP <= UB(u,v) = max_{j, y in Y_j} [ Mub_j - u_d.Ad'_j - u_s.S(j,y) + v.AG_j ]       (pricing computes exactly this)
# Master: artificial columns with modest penalty PEN on every equality row (always feasible; no big-M phase 1).
# Stabilisation: Wentges smoothing  u_sep = a*u_stab + (1-a)*u_rmp; u_stab <- u_sep when UB(u_sep) improves.
import sys, os, time, pickle, numpy as np
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cg39.py')).read(); src=src[:src.index("cols=[]   # (j, y sparse dict)")]
exec(src)
from scipy.sparse import coo_matrix, hstack, identity, csr_matrix as C
PEN=float(os.environ.get('PEN','200')); ALPHA=float(os.environ.get('ALPHA','0.5')); NADD=int(os.environ.get('NADD','2000'))
MAXIT=int(os.environ.get('MAXIT','60')); TOL=float(os.environ.get('TOL','1e-3'))
# all symmetry rows up front: unordered label pairs a<b
pairs_ab=[(a,b) for a in range(nL) for b in range(a+1,nL)]; SR={symrow(a,b):k for k,(a,b) in enumerate(pairs_ab)}; ns=len(SR)
nd=nr-1   # duality rows 0..nr-2, row nr-1 = normalisation
print("sym rows (all, up front)",ns,"duality rows",nd,"agg rows",ng,flush=True)
live=[g for g,js in groups.items() if [j for j in js if j not in dead_local]]
def price(ud,us,v,muv=None):
    """UB(u,v) and best (j,y) per group. ud: duality duals (nd), us: sym duals (ns), v>=0 (ng)."""
    base=(mu if muv is None else muv)-(Ad[:nd,:].T@ud)+AG.T@v
    out=[]; ub=-np.inf
    for g in live:
        js=[j for j in groups[g] if j not in dead_local]; a=g[0]
        w=np.zeros(nL)
        for L in range(nL):
            if L==a: continue
            sg=1.0 if a<L else -1.0
            w[L]=-sg*us[SR[symrow(a,L)]]
        val,y=local(js[0],w)
        jb=max(js,key=lambda j:base[j]); tot=base[jb]+val
        ub=max(ub,tot); out.append((tot,jb,y))
    return ub,out
def colvec(j,y):
    ri=[];vv=[]
    st,en=Ad.indptr[j],Ad.indptr[j+1]; ri+=Ad.indices[st:en].tolist(); vv+=Ad.data[st:en].tolist()
    a=la[j]
    for L in np.nonzero(y>1e-12)[0]:
        if L==a: continue
        ri.append(nr+SR[symrow(a,L)]); vv.append(float(y[L]) if a<L else -float(y[L]))
    return ri,vv
cols=[]; CR=[];CV=[]
def master(phase):
    m=len(cols); neq=nr+ns
    ri=[];ci=[];vv=[]
    for c in range(m): ri+=CR[c]; ci+=[c]*len(CR[c]); vv+=CV[c]
    Meq=coo_matrix((vv,(ri,ci)),shape=(neq,m)).tocsr()
    G=np.array([AG[:,cols[c][0]] for c in range(m)]).T
    Aeq=hstack([Meq,identity(neq),-identity(neq),C((neq,ng))]).tocsr()
    Aub=hstack([C(-G),C((ng,2*neq)),-identity(ng)]).tocsr()
    beq=np.zeros(neq); beq[nr-1]=1.0
    cvec=np.concatenate([[(-mu[cols[c][0]] if phase==2 else 0.0) for c in range(m)],(PEN if phase==2 else 1.0)*np.ones(2*neq+ng)])
    # phase 2: artificials fixed at 0 (phase 1 ended with a feasible restricted master, and adding columns keeps it feasible),
    # so the RMP is the true restricted LP and its duals are exact (no penalty box).
    bnds=[(0,None)]*m+([(0,None)]*(2*neq+ng) if phase==1 else [(0,0)]*(2*neq+ng))
    r=linprog(cvec,A_eq=Aeq,b_eq=beq,A_ub=Aub,b_ub=np.zeros(ng),bounds=bnds,method='highs')
    return r,m,neq
# init: price at u=0
ud_s=np.zeros(nd); us_s=np.zeros(ns); v_s=np.zeros(ng)
best_ub,out=price(ud_s,us_s,v_s); print("UB(0) = %.4f"%best_ub,flush=True)
seen=set()
def add(cands):
    k=0
    for tot,j,y in cands:
        key=(j,tuple(np.round(y,9)))
        if key in seen: continue
        seen.add(key); cols.append((j,y)); r_,v_=colvec(j,y); CR.append(r_); CV.append(v_); k+=1
        if k>=NADD: break
    return k
add(sorted(out,key=lambda t:-t[0]))
if os.environ.get('INIT'):
    D0=pickle.load(open(os.environ['INIT'],'rb'))
    for j,y in D0['cols']:
        key=(j,tuple(np.round(y,9)))
        if key in seen: continue
        seen.add(key); cols.append((j,y)); r_,v_=colvec(j,y); CR.append(r_); CV.append(v_)
    print("INIT: loaded",len(D0['cols']),"columns; total",len(cols),flush=True)
t0=time.time(); hist=[]; phase=1; zero=np.zeros(len(mu)); stab_set=False
for it in range(1,MAXIT+1):
    r,m,neq=master(phase)
    if r.status!=0: print("master status",r.status,r.message,flush=True); break
    ye=r.eqlin.marginals; yu=r.ineqlin.marginals
    ud_r=-ye[:nd]; us_r=-ye[nr:nr+ns]; v_r=np.maximum(-yu,0); u_conv=-ye[nr-1]
    art=r.x[m:].sum()
    if phase==1:
        # Farkas pricing: columns have cost 0; profit = -(u . a_col) (incl. conv dual); add those with profit > 0
        _,out=price(ud_r,us_r,v_r,zero); tag='farkas'
        cand=[(tot-u_conv,j,y) for tot,j,y in out if tot-u_conv>1e-9]
        cand.sort(key=lambda t:-t[0]); k=add(cand)
        print("it %d P1 cols %d art %.6g | farkas cols %d added %d %.0fs"%(it,m,art,len(cand),k,time.time()-t0),flush=True)
        if art<1e-9: phase=2; print("  phase 1 done: restricted master feasible",flush=True); continue
        if not cand: print("PHASE1 INFEASIBLE: no column can reduce artificials => LP infeasible (needs exact Farkas cert)",flush=True); break
        continue
    zr=-(r.fun-PEN*art)
    if not stab_set and art<1e-9: ud_s,us_s,v_s=ud_r.copy(),us_r.copy(),v_r.copy(); stab_set=True; ub0,_o=price(ud_s,us_s,v_s); best_ub=min(best_ub,ub0); print("  center <- first phase-2 duals, UB %.4f"%best_ub,flush=True)
    a=ALPHA
    ud=a*ud_s+(1-a)*ud_r; us=a*us_s+(1-a)*us_r; v=a*v_s+(1-a)*v_r
    ub,out=price(ud,us,v)
    if ub<best_ub-1e-9: best_ub=ub; ud_s,us_s,v_s=ud,us,v; tag='serious'
    else: tag='null'
    base_r=mu-(Ad[:nd,:].T@ud_r)+AG.T@v_r
    cand=[]
    for tot,j,y in out:
        ri_,vv_=colvec(j,y)
        pr=base_r[j]-sum(us_r[k-nr]*x for k,x in zip(ri_,vv_) if k>=nr)-u_conv
        if pr>1e-7: cand.append((pr,j,y))
    cand.sort(key=lambda t:-t[0]); k=add(cand)
    hist.append((it,zr,art,best_ub))
    print("it %d P2 cols %d RMP %.4f art %.3g | UB(sep) %.4f %s | best UB %.4f | added %d (posrc %d) %.0fs"%(it,m,zr,art,ub,tag,best_ub,k,len(cand),time.time()-t0),flush=True)
    pickle.dump(dict(cols=cols,x=r.x[:m],labs=LSET,idx=idx,best_ub=best_ub,stab=(ud_s,us_s,v_s),hist=hist),open(os.environ.get('OUTPKL','/var/tmp/e934/r40_cg.pkl'),'wb'))
    if best_ub<0: print("CLOSES: true LP bound < 0",flush=True); break
    if art<1e-9 and best_ub-zr<TOL: print("CONVERGED",flush=True); break
    if k==0 and tag=='null': ALPHA=max(0.0,ALPHA-0.25); print("  no new columns; alpha ->",ALPHA,flush=True)
zr=-(r.fun-PEN*r.x[m:].sum()) if phase==2 else float('nan')
print("FINAL phase",phase,"best UB %.4f, RMP %.4f art %.3g"%(best_ub,zr,art),flush=True)
x=r.x[:m]; sup=sorted([(x[c],c) for c in range(m) if x[c]>1e-9],reverse=True)
for w,c in sup[:25]:
    j,y=cols[c]; i=idx[j]; p=P[i]
    print("  %.4f Mub %.1f"%(w,mu[j]),i,(p['cp2'],p['cp3'],p['e'],p['lam2']),'lab',LSET[la[j]],flush=True)
print("SUPPORT_C6POS",','.join(str(idx[cols[c][0]]) for w,c in sup if c6[cols[c][0]]>=1))
