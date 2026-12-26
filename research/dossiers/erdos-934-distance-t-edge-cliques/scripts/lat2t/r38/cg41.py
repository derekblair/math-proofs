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
# Round 40 box-step (trust-region) master: dual box |u - uc| <= DEL on duality+symmetry rows and 0 <= v <= vc+DEL on the
# aggregated rows, realised by primal box columns (+-e_k with costs from the center). Any (u,v) gives the true bound UB(u,v).
DEL=float(os.environ.get('DEL','20'))
def master(uc_d,uc_s,vc,DEL):
    m=len(cols); neq=nr+ns
    ri=[];ci=[];vv=[]
    for c in range(m): ri+=CR[c]; ci+=[c]*len(CR[c]); vv+=CV[c]
    Meq=coo_matrix((vv,(ri,ci)),shape=(neq,m)).tocsr()
    G=np.array([AG[:,cols[c][0]] for c in range(m)]).T
    boxrows=[k for k in range(neq) if k!=nr-1]; nb=len(boxrows)
    Bp=coo_matrix((np.ones(nb),(boxrows,range(nb))),shape=(neq,nb)).tocsr()
    uc=np.zeros(neq); uc[:nd]=uc_d; uc[nr:]=uc_s
    # min-form duals y = -u. Column +e_k, cost (-uc_k+DEL) => y_k <= -uc_k+DEL ; column -e_k, cost (uc_k+DEL) => y_k >= -uc_k-DEL
    Aeq=hstack([Meq,Bp,-Bp,C((neq,ng))]).tocsr()
    Aub=hstack([C(-G),C((ng,2*nb)),-identity(ng)]).tocsr()
    beq=np.zeros(neq); beq[nr-1]=1.0
    cvec=np.concatenate([[-mu[cols[c][0]] for c in range(m)],-uc[boxrows]+DEL,uc[boxrows]+DEL,vc+DEL])
    r=linprog(cvec,A_eq=Aeq,b_eq=beq,A_ub=Aub,b_ub=np.zeros(ng),bounds=(0,None),method='highs')
    return r,m,neq
def addcols(cands,cap):
    k=0
    for tot,j,y in cands:
        key=(j,tuple(np.round(y,9)))
        if key in seen: continue
        seen.add(key); cols.append((j,y)); r_,v_=colvec(j,y); CR.append(r_); CV.append(v_); k+=1
        if k>=cap: break
    return k
seen=set()
uc_d=np.zeros(nd); uc_s=np.zeros(ns); vc=np.zeros(ng)
best_ub,out=price(uc_d,uc_s,vc); print("UB(0) = %.4f"%best_ub,flush=True)
addcols(sorted(out,key=lambda t:-t[0]),NADD)
if os.environ.get('INIT'):
    D0=pickle.load(open(os.environ['INIT'],'rb')); addcols([(0,j,y) for j,y in D0['cols']],10**9); print("INIT cols",len(cols),flush=True)
t0=time.time(); hist=[]; best_u=(uc_d,uc_s,vc)
for it in range(1,MAXIT+1):
    r,m,neq=master(uc_d,uc_s,vc,DEL)
    if r.status!=0: print("master status",r.status,r.message,flush=True); break
    ye=r.eqlin.marginals; yu=r.ineqlin.marginals
    ud=-ye[:nd]; us=-ye[nr:nr+ns]; v=np.maximum(-yu,0); u_conv=-ye[nr-1]
    boxact=r.x[m:].sum(); zr=-r.fun
    ub,out=price(ud,us,v)
    if ub<best_ub-1e-6: best_ub=ub; uc_d,uc_s,vc=ud,us,v; tag='serious'; best_u=(ud,us,v)
    else: tag='null'
    cand=[(tot-u_conv,j,y) for tot,j,y in out if tot-u_conv>1e-7]
    cand.sort(key=lambda t:-t[0]); k=addcols(cand,NADD)
    hist.append((it,zr,boxact,ub,best_ub,DEL))
    print("it %d cols %d boxRMP %.4f boxact %.3g | UB(u) %.4f %s | best UB %.4f | DEL %.3g added %d (posrc %d) %.0fs"%(it,m,zr,boxact,ub,tag,best_ub,DEL,k,len(cand),time.time()-t0),flush=True)
    pickle.dump(dict(cols=cols,labs=LSET,idx=idx,best_ub=best_ub,best_u=best_u,hist=hist),open(os.environ.get('OUTPKL','/var/tmp/e934/r40_box.pkl'),'wb'))
    if best_ub<0: print("CLOSES: true LP bound < 0",flush=True); break
    if not cand and boxact<1e-9: print("CONVERGED: exact LP optimum = %.4f"%zr,flush=True); break
    if not cand: DEL*=2      # model exact inside the box but box binding: enlarge
    elif tag=='null' and k==0: DEL/=2
print("FINAL best UB %.4f"%best_ub,flush=True)
