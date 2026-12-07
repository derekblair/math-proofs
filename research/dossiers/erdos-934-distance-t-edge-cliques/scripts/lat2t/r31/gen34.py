# Round 34: gen34 = gen32d (exact patterns + PS + AR) for all cp=e=0 survivors and for e=1, with hybrid pricing.
#  - Heuristic pricing: exact enumeration restricted to multisets with at most R non-clean members (any column found is valid).
#  - Exact pricing: a MIP over all classes containing j (z_c integer, w_c binary) with (star') validity, AR as the linear row
#    sum_c z_c (lev_c + [c non-clean]) <= N_W, and per-type multiplicity sum_{c in t} z_c <= count_t (members are distinct vertices).
#    'infeasible' is declared only when the exact MIP finds no column with rc < -1e-7 on every branch.
#  - e = 1 (extra > 0): at most `extra` y are unconstrained (30.3: (star') can fail only for y in {y1, y2} or for y with a neighbour
#    in N(y1) u N(y2); 42 plus the 2 endpoints gives 44). Free y: variables a_j (free y in branch j) and u_{j,c} (edges from free y to
#    class c), with u in row L(j,c), a_j in row Q(j), sum_c u_{j,c} <= 5 a_j, and sum_j a_j <= extra.
#    The constrained y keep exactly 5 N4-neighbours (only y1, y2 have a lateral edge, and they are free).
import sys, time, pickle, itertools, math, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, hstack
import gen32, gen32b, gen32c, gen32d
B=range(6); sig=gen32b.sig
class HPricer(gen32d.PricerAR):
    def __init__(s,types,C,R=2,maxms=5_000_000):   # memory cap: the box has about 3-4 GB free
        s.C=C; s.geo=[]; seen=set()
        for c in C:
            g=(c['ti'],c['S'],tuple(c['f'][i] for i in c['S']))
            if 0 in c['S'] and g not in seen: seen.add(g); s.geo.append((g,c['m']))
        s.idx={}
        for ci,c in enumerate(C): s.idx.setdefault((c['ti'],c['S'],tuple(c['f'][i] for i in c['S'])),[]).append(ci)
        G=len(s.geo); s.G=G
        noncl_ti=set(ti for ti,(t,c) in enumerate(types) if c and t[0]!=t[2]); cnt={ti:c for ti,(t,c) in enumerate(types)}
        gc=[g for g in range(G) if s.geo[g][0][0] not in noncl_ti]; gn=[g for g in range(G) if s.geo[g][0][0] in noncl_ti]
        out=[]
        for r in range(0,min(R,5)+1):
            NM=[nm for nm in itertools.combinations_with_replacement(gn,r)
                if all(sum(1 for x in nm if s.geo[x][0][0]==ti)<=cnt[ti] for ti in noncl_ti)]
            CM=list(itertools.combinations_with_replacement(gc,5-r))
            if len(out)+len(NM)*len(CM)>maxms: continue
            for nm in NM:
                for cm in CM: out.append(cm+nm)
        s.M=np.array(out,dtype=np.int16); s.nms=len(out)
        fv=np.zeros((G,6),np.int8)
        for g,((ti,S,f),m) in enumerate(s.geo):
            for i,v in zip(S,f): fv[g,i]=v
        F=fv[s.M[:,0]].astype(np.int8)
        for k in range(1,5): F+=fv[s.M[:,k]]
        s.mg=np.array([m for _,m in s.geo]); s.miss=[[i for i in B if i not in S] for (ti,S,f),m in s.geo]
        pw=np.zeros((G,6),np.int32)
        for g in range(G):
            for r_,i in enumerate(s.miss[g]): pw[g,i]=max(1,s.mg[g])**r_
        cap=np.maximum(s.mg-1,0); s.codes=np.zeros((s.nms,5),np.int32)
        for k in range(5):
            g=s.M[:,k]; s.codes[:,k]=(pw[g]*np.minimum(F,cap[g][:,None])).sum(1)
        del F
        s.size=[max(1,s.mg[g])**len(s.miss[g]) for g in range(G)]; s.off=np.concatenate([[0],np.cumsum(s.size)[:-1]]).astype(np.int64)
        for k in range(5): s.codes[:,k]+=s.off[s.M[:,k]]
        s.setup_ar(types)
def mip_price(j,types,C,lamL,lamQ,NW,Dm,tl=300):
    cand=[c for c in range(len(C)) if j in C[c]['S']]; K=len(cand)
    noncl_ti=set(ti for ti,(t,c) in enumerate(types) if c and t[0]!=t[2])
    rows=[];lo=[];hi=[]
    def add(r,l,h): rows.append(r); lo.append(l); hi.append(h)
    add(np.concatenate([np.ones(K),np.zeros(K)]),5,5)
    for a in range(K):
        r=np.zeros(2*K); r[a]=1; r[K+a]=-5; add(r,-np.inf,0)
        r=np.zeros(2*K); r[a]=1; r[K+a]=-1; add(r,0,np.inf)
    fv={i:np.array([C[c]['f'].get(i,0) for c in cand],float) for i in B}
    for a,c in enumerate(cand):
        for i,d in C[c]['D'].items():
            need=C[c]['m']-1-d
            if need>0:
                r=np.concatenate([fv[i],np.zeros(K)]); r[K+a]-=need; add(r,0,np.inf)
    r=np.zeros(2*K)
    for a,c in enumerate(cand): r[a]=math.ceil(sum(C[c]['D'].values())/Dm)+(1 if C[c]['ti'] in noncl_ti else 0)
    add(r,-np.inf,NW)
    for ti,(t,cn) in enumerate(types):
        if cn and cn<5:
            r=np.zeros(2*K)
            for a,c in enumerate(cand):
                if C[c]['ti']==ti: r[a]=1
            if r.any(): add(r,-np.inf,cn)
    obj=np.concatenate([-np.array([lamL.get(c,0) for c in cand]),np.zeros(K)])
    res=milp(obj,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=np.ones(2*K),
             bounds=Bounds(np.zeros(2*K),np.concatenate([5*np.ones(K),np.ones(K)])),options={'time_limit':tl,'mip_rel_gap':0})
    if res.x is None: return None,None,False
    z=np.round(res.x[:K]).astype(int); pat=tuple(sorted(sum(([cand[a]]*z[a] for a in range(K) if z[a]),[])))
    # proven optimum needed for exactness: a dual bound below -1e-7 relative to lamQ would also be acceptable
    opt=(res.status==0)
    bound=getattr(res,'mip_dual_bound',res.fun)
    return res.fun-lamQ,pat,(opt,bound-lamQ)
def lp(p,extra=0,maxit=400,verbose=False,topk=200,R=2):
    types,C,rows,rhs,kind,META=gen32.build(p); gen32c.ps_rows(types,C,rows,rhs,kind,META)
    nc=len(C); nv=nc; vub=[ [c for ti,(t,c) in enumerate(types)][C[c]['ti']] for c in range(nc)]
    if extra:
        for j in B:
            aj=nv; nv+=1; vub.append(25); rows[META[('Q',j)]][aj]=1
            ur={}
            for c in range(nc):
                if ('L',j,c) in META: rows[META[('L',j,c)]][nv]=1; ur[nv]=1; nv+=1; vub.append(125)
            ur[aj]=-5; rows.append(ur); rhs.append(0); kind.append('ub')
        rows.append({nc+sum(1 for _ in [])+0:0}); rows.pop()
        arow={}
        for j in B: pass
        # sum_j a_j <= extra: the a_j indices are the first new index of each branch block
        idx=nc; ar={}
        for j in B:
            ar[idx]=1; idx+=1+sum(1 for c in range(nc) if ('L',j,c) in META)
        rows.append(ar); rhs.append(extra); kind.append('ub')
    t0=time.time(); PR=HPricer(types,C,R=R)
    if verbose: print('  classes',nc,'vars',nv,'geometries',PR.G,'heur multisets',PR.nms,'NW',PR.NW,'%.0fs'%(time.time()-t0),flush=True)
    eq=[r for r in range(len(rows)) if kind[r]=='eq']; ub=[r for r in range(len(rows)) if kind[r]=='ub']; ep={r:t for t,r in enumerate(eq)}
    def mat(rs):
        d=[];ri=[];ci=[]
        for t,r in enumerate(rs):
            for c,v in rows[r].items(): d.append(v); ri.append(t); ci.append(c)
        return csr_matrix((d,(ri,ci)),shape=(len(rs),nv))
    Aeq0=mat(eq); Aub0=mat(ub); ne=len(eq); nu=len(ub)
    beq=np.array([rhs[r] for r in eq],float); bub=np.array([rhs[r] for r in ub],float)
    cols=[]; colset=set(); exact_mode=False
    for it in range(maxit):
        ri=[];ci=[]
        for t,(j,pat) in enumerate(cols):
            for c in pat: ri.append(ep[META[('L',j,c)]]); ci.append(t)
            ri.append(ep[META[('Q',j)]]); ci.append(t)
        E=csr_matrix((np.ones(len(ri)),(ri,ci)),shape=(ne,len(cols)))
        Aeq=hstack([Aeq0,csr_matrix(np.eye(ne)),-csr_matrix(np.eye(ne)),E]).tocsr()
        Aub=hstack([Aub0,csr_matrix((nu,2*ne+len(cols)))]).tocsr()
        cost=np.concatenate([np.zeros(nv),np.ones(2*ne),np.zeros(len(cols))])
        res=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,u) for u in vub]+[(0,None)]*(2*ne)+[(0,25)]*len(cols),method='highs')
        if res.status!=0: return 'lperr',it,None
        if res.fun<1e-7: return 'feasible',it,res
        lam=res.eqlin.marginals; new=[]; minrc=0; allopt=True
        for j in B:
            lamL={c:lam[ep[META[('L',j,c)]]] for c in range(nc) if ('L',j,c) in META}; lQ=lam[ep[META[('Q',j)]]]
            if not exact_mode:
                rc,pats=PR.price(j,lamL,lQ,topk)
            else:
                rc,pat,(opt,bnd)=mip_price(j,types,C,lamL,lQ,PR.NW,PR.Dm)
                pats=[pat] if (pat is not None and rc<-1e-7) else []
                if not opt and bnd< -1e-7: allopt=False
            minrc=min(minrc,rc if rc is not None else 0)
            for pat in pats:
                if (j,pat) not in colset: new.append((j,pat)); colset.add((j,pat))
        if verbose: print('  it',it,'exact' if exact_mode else 'heur','phase1 %.6f'%res.fun,'cols',len(cols),'new',len(new),'minrc %.3g'%minrc,'%.0fs'%(time.time()-t0),flush=True)
        if not new:
            if not exact_mode: exact_mode=True; continue
            return ('infeasible' if allopt else 'stalled'),it,(res,cols)
        if exact_mode and len(new)<6: pass
        cols+=new
        if exact_mode and new: exact_mode=False   # back to the cheap pricing after an exact round finds columns
    return 'maxit',maxit,None
if __name__=='__main__':
    sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    E=1 if '-e1' in sys.argv else 0
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==0 and KP[k]['e']==E]
    if '-233' in sys.argv: sel=[p for p in sel if any(t[:3]==(2,3,3) for t,c in p['types'])]
    if '-non233' in sys.argv: sel=[p for p in sel if not any(t[:3]==(2,3,3) for t,c in p['types'])]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time(); st,it,_=lp(p,extra=44 if E else 0,verbose='-v' in sys.argv)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
