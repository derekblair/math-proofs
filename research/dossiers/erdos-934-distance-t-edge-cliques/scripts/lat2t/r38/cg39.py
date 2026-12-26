# Round 39: refined pair LP by column generation (Dantzig-Wolfe over profiles).
# Master variables lam[p,k] >= 0: share of roots with profile p whose normalised neighbour-label vector is y^(k) in Y_p.
# Neighbour label lab(q) = (c6(q), e(q), n_{m=4}(q), n_{m=1}(q)); with --split S, profiles in S get exact labels ('P', i).
# Local polytope Y_p (per root, per unit mass; all per-root facts):
#   sum_L y_L = 6; 2c6(p)+Xlo <= sum_L c6(L) y_L <= 2c6(p)+Xhi (6-loc, Thm 3A);
#   e(p) = 0:  sum_L e(L) y_L = R(p) (Thm 3B);  sum_L n4(L) y_L >= D4(p), sum_L n1(L) y_L >= D1(p) (Step 3 per root:
#   x in D_i lies in N4(u_i) with m_{u_i}(x) = 6 - m_v(x); D_m'(p) = sum_x [m_x = 6-m'] (6-k_x)).
# Master rows: sum lam = 1, duality (Lemma 24.1), aggregated 7-loc/6-loc/3B/S3 rows, edge symmetry between label classes.
# Objective max sum lam Mub_p. Artificial slacks (penalty BIG) keep the restricted master feasible.
import sys, os, time, pickle, numpy as np
src=open('lp38.py').read(); src=src[:src.index("G=np.array(rows,dtype=float)")]
sys.argv=[sys.argv[0]]+sys.argv[1:]; exec(src)
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix
SPLIT=set()
if os.environ.get('SPLIT'): SPLIT=set(int(a) for a in os.environ['SPLIT'].split(','))
n=len(idx); BIG=1e4
def nm(c,m): return sum(v for t,v in c.items() if t[1]==m)
c6=np.array([P[i]['cp2']+3*P[i]['cp3'] for i in idx]); ee=np.array([P[i]['e'] for i in idx])
n4=np.array([nm(c,4) for c in TC]); n1=np.array([nm(c,1) for c in TC])
def lab(j): return ('P',idx[j]) if idx[j] in SPLIT else (int(c6[j]),int(ee[j]),int(n4[j]),int(n1[j]))
LABS=[lab(j) for j in range(n)]; LSET=sorted(set(LABS),key=str); LI={L:k for k,L in enumerate(LSET)}; nL=len(LSET)
Lc6=np.array([c6[[j for j in range(n) if LABS[j]==L][0]] for L in LSET]) if False else None
first={}
for j,L in enumerate(LABS): first.setdefault(L,j)
Lc6=np.array([c6[first[L]] for L in LSET]); Le=np.array([ee[first[L]] for L in LSET]); Ln4=np.array([n4[first[L]] for L in LSET]); Ln1=np.array([n1[first[L]] for L in LSET])
la=np.array([LI[L] for L in LABS])
Xlo=np.array([csum(P[i],0) for i in idx]); Xhi=np.array([csum(P[i],1)+3*comb(P[i]['e'],2)+comb(P[i]['cp2']+P[i]['cp3'],2)+comb(P[i]['cp3'],2) for i in idx])
Rv=np.array([R(c) for c in TC])
D4=np.array([sum(v*(6-t[0]) for t,v in c.items() if t[1]==2) for c in TC]); D1=np.array([sum(v*(6-t[0]) for t,v in c.items() if t[1]==5) for c in TC])
print("profiles",n,"labels",nL,flush=True)
# fixed parts
Ad=A.tocsc()           # duality + normalisation (eq), shape nr x n
AG=np.array(rows,dtype=float)   # aggregated rows (>= 0), shape 9 x n  (7LP,6fwd,6rev,3Bagg,S3agg m1..5)
nr=Ad.shape[0]; ng=AG.shape[0]
def symrow(a,b): return a*nL+b if a<b else b*nL+a     # key of unordered label pair
# local LP solved per group
def local(j,w):
    """max sum_L w_L y_L over Y_p (w over labels). Returns (val, y) or (None,None) if Y_p empty."""
    Aeq=[np.ones(nL)]; beq=[6.0]; Aub=[Lc6.astype(float),-Lc6.astype(float)]; bub=[2*c6[j]+Xhi[j],-(2*c6[j]+Xlo[j])]
    if ee[j]==0:
        Aeq.append(Le.astype(float)); beq.append(float(Rv[j]))
        Aub.append(-Ln4.astype(float)); bub.append(-float(D4[j])); Aub.append(-Ln1.astype(float)); bub.append(-float(D1[j]))
    r=linprog(-w,A_eq=np.array(Aeq),b_eq=beq,A_ub=np.array(Aub),b_ub=bub,bounds=(0,None),method='highs')
    if r.status==2: return None,None          # round 40 fix (Brian, c03248eb _14): ONLY status 2 = infeasible = Y_p empty
    if r.status!=0: raise RuntimeError('local LP status %d: UNRESOLVED (not a kill)'%r.status)
    return -r.fun, r.x
gkey=[(la[j],c6[j],Xlo[j],Xhi[j],ee[j]==0,Rv[j] if ee[j]==0 else 0,D4[j] if ee[j]==0 else 0,D1[j] if ee[j]==0 else 0) for j in range(n)]
groups={}
for j,g in enumerate(gkey): groups.setdefault(g,[]).append(j)
print("pricing groups",len(groups),flush=True)
# per-root emptiness check of Y_p (kills)
dead_local=set()
for g,js in groups.items():
    v,_=local(js[0],np.zeros(nL))
    if v is None: dead_local|=set(js)
print("profiles with empty Y_p (per-root pair kills):",len(dead_local),flush=True)
cols=[]   # (j, y sparse dict)
symkeys={}
def master():
    # build restricted master
    m=len(cols); keys={}
    for j,y in cols:
        for L,v in y.items():
            if L!=la[j]: keys.setdefault(symrow(la[j],L),len(keys))
    ns=len(keys)
    ri=[];ci=[];vv=[]
    for c,(j,y) in enumerate(cols):
        st,en=Ad.indptr[j],Ad.indptr[j+1]
        ri+=Ad.indices[st:en].tolist(); ci+=[c]*(en-st); vv+=Ad.data[st:en].tolist()
        for L,v in y.items():
            if L==la[j]: continue
            ri.append(nr+keys[symrow(la[j],L)]); ci.append(c); vv.append(v if la[j]<L else -v)
    neq=nr+ns
    # slacks: eq rows +/-, ub rows one
    Meq=coo_matrix((vv,(ri,ci)),shape=(neq,m)).tocsr()
    from scipy.sparse import hstack, identity, csr_matrix as C
    Aeq=hstack([Meq,identity(neq),-identity(neq),C((neq,ng))]).tocsr()
    G=np.array([AG[:,j] for j,y in cols]).T if m else np.zeros((ng,0))
    Aub=hstack([C(-G),C((ng,2*neq)),-identity(ng)]).tocsr()
    beq=np.zeros(neq); beq[nr-1]=1.0
    cvec=np.concatenate([[-mu[j] for j,y in cols],BIG*np.ones(2*neq+ng)])
    r=linprog(cvec,A_eq=Aeq,b_eq=beq,A_ub=Aub,b_ub=np.zeros(ng),bounds=(0,None),method='highs')
    return r,keys,m,neq
it=0; t0=time.time()
while True:
    it+=1
    r,keys,m,neq=master()
    if r.status!=0: print("master status",r.status,r.message); break
    ue=r.eqlin.marginals; uu=r.ineqlin.marginals
    slack=r.x[m:].sum()
    # duals for symmetry rows: those not in the master have dual 0 (row absent = relaxation; pricing w.r.t. present rows,
    # and a column creating a new row gets that row with dual estimated 0)
    usym={k:ue[nr+v] for k,v in keys.items()}
    # fixed reduced-cost part for every profile: -mu - ue_d . Ad[:,j] + uu . AG[:,j]
    fix=-mu-(Ad.T@ue[:nr])+AG.T@uu
    best=[]
    for g,js in groups.items():
        js2=[j for j in js if j not in dead_local]
        if not js2: continue
        a=g[0]
        w=np.zeros(nL)
        for L in range(nL):
            if L==a: continue
            k=symrow(a,L)
            if k in usym: w[L]=(1 if a<L else -1)*usym[k]
        v,y=local(js2[0],w)
        if v is None: continue
        jbest=min(js2,key=lambda j:fix[j]); d=fix[jbest]-v
        if d<-1e-7: best.append((d,jbest,{L:float(y[L]) for L in np.nonzero(y>1e-12)[0]}))
    best.sort(key=lambda t:t[0])
    obj=-(r.fun-BIG*slack)
    print("it",it,"cols",m,"symrows",len(keys),"master obj(Mub part) %.4f slack %.3g"%(obj,slack),"neg cols",len(best),"min rc %.4g"%(best[0][0] if best else 0),"%.0fs"%(time.time()-t0),flush=True)
    if not best: break
    for d,j,y in best[:int(os.environ.get('NADD','300'))]: cols.append((j,{int(k):v for k,v in y.items()}))
    if it>=int(os.environ.get('MAXIT','200')): break
pickle.dump(dict(cols=cols,x=r.x[:m],labs=LSET,idx=idx),open('/var/tmp/e934/r39_cg.pkl','wb'))
x=r.x[:m]; sup=sorted([(x[c],c) for c in range(m) if x[c]>1e-9],reverse=True)
print("FINAL max sum pi Mub = %.4f (slack %.3g)"%(-(r.fun-BIG*r.x[m:].sum()),r.x[m:].sum()))
for w,c in sup[:25]:
    j,y=cols[c]; i=idx[j]; p=P[i]
    print("  %.4f Mub %.1f"%(w,mu[j]),i,(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],'lab',LSET[la[j]],'nbr',{str(LSET[L]):round(v,3) for L,v in y.items()},flush=True)
print("SUPPORT_C6POS",','.join(str(idx[cols[c][0]]) for w,c in sup if c6[cols[c][0]]>=1))
