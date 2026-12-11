# Round 35: e = 1 roots with partly-free neighbourhoods (replaces the 42/44 free-y allowance).
# Setting: cp = 0, e = 1, a lateral edge y1y2 with y1 in branch j1 and y2 in branch j2, j1 != j2 (the same branch gives a C3 or C5).
# By S6 symmetry (the model is branch-symmetric) take j1 = 0 and j2 = 1.
#  - y1 and y2 have 4 N4-neighbours each. They are distinct (a common neighbour would make a triangle), so X* = N(y1) u N(y2) in N4 has
#    exactly 8 vertices: 4 tagged s1 (adjacent to y1, so 0 in S) and 4 tagged s2 (1 in S).
#  - (star') holds for every pair (x, y) with y not in {y1, y2} and x not in X* (30.3; the D-rewrite uses only the clique rule).
#    So every y other than y1, y2 gets an exact pattern whose untagged members satisfy (star'); tagged members are exempt but count in F.
#  - A y other than y1, y2 has at most one s1 member (two would give the 4-cycle y-x-y1-x'-y) and at most one s2 member.
#  - AR, PS, Bi are structural (girth, clique rule, degrees), so they hold as before.
#  - Linking: L(j,c) gives sum_pat q mult = n_c f_c(j) - [c tagged s1 and j = 0] n_c - [c tagged s2 and j = 1] n_c. Q(j) gives
#    sum_pat q = 25 - [j in {0,1}].
# Pricing: the same hybrid as gen34 (heuristic enumeration with R <= 2 non-clean members, then an exact MIP), with tag rows.
import sys, time, pickle, itertools, math, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, hstack
import gen32, gen32b, gen32c, gen32d, gen34
B=range(6); sig=gen32b.sig
def build_e1(p):
    types,C0=gen32.classes(p); T0=len(types)
    C=[]
    for c in C0:
        C.append({**c,'tag':0})
        if 0 in c['S']: C.append({**c,'tag':1,'ti':c['ti']+T0})
        if 1 in c['S']: C.append({**c,'tag':2,'ti':c['ti']+2*T0})
    types_e=types+types+types; nc=len(C)
    rows=[];rhs=[];kind=[];META={}
    for ti,(t,cnt) in enumerate(types):
        if cnt==0: continue
        rows.append({c:1 for c in range(nc) if C[c]['ti']%T0==ti}); rhs.append(cnt); kind.append('eq')
    for tg in (1,2):
        rows.append({c:1 for c in range(nc) if C[c]['tag']==tg}); rhs.append(4); kind.append('eq')
    for j in B:
        for c in range(nc):
            if j in C[c]['S']:
                coef=C[c]['f'][j]-(1 if (C[c]['tag']==1 and j==0) or (C[c]['tag']==2 and j==1) else 0)
                META[('L',j,c)]=len(rows); rows.append({c:-coef} if coef else {}); rhs.append(0); kind.append('eq')
        META[('Q',j)]=len(rows); rows.append({}); rhs.append(25-(1 if j in (0,1) else 0)); kind.append('eq')
    for i in B:
        r={}
        for c in range(nc):
            v=C[c]['D'].get(i,0)-(6-C[c]['m'])*max(0,C[c]['f'].get(i,0)-1)
            if v: r[c]=v
        rows.append(r); rhs.append(0); kind.append('ub')
    gen32c.ps_rows(types_e,C,rows,rhs,kind,META)
    return types,types_e,C,rows,rhs,kind,META
class E1Pricer(gen34.HPricer):
    def __init__(s,types,types_e,C,R=2,maxms=5_000_000):
        gen34.HPricer.__init__(s,types_e,C,R=R,maxms=maxms*3)
        # NW from the real types; tag filter: at most one s1 and one s2 member per pattern
        nonc=[(t,c) for t,c in types if c and t[0]!=t[2]]; s.NW=sum(c for t,c in nonc); s.L=s.NW
        T0=len(types)
        isnc=np.array([1 if (s.geo[g][0][0]%T0) in [ti for ti,(t,c) in enumerate(types) if c and t[0]!=t[2]] else 0 for g in range(s.G)])
        s.bud=(s.NW-isnc[s.M].sum(1)).astype(np.int16)
        tg=np.array([s.geo[g][0][0]//T0 for g in range(s.G)])
        bad=((tg[s.M]==1).sum(1)>1)|((tg[s.M]==2).sum(1)>1)
        s.bud[bad]=-1
    def tables_lev(s,j,lamL):
        L=s.L; T=np.full((sum(s.size),L+1),-np.inf); A=np.full((sum(s.size),L+1),-1,np.int64)
        for g,((ti,S,f),m) in enumerate(s.geo):
            Sj=tuple(sorted(sig(j,x) for x in S)); fj=dict((sig(j,x),v) for x,v in zip(S,f)); key=(ti,Sj,tuple(fj[i] for i in Sj))
            cl=s.idx.get(key,[]); base=max(1,m); miss=s.miss[g]
            for code in range(s.size[g]):
                capF=[];cc=code
                for _ in miss: capF.append(cc%base); cc//=base
                for ci in cl:
                    D=s.C[ci]['D']
                    if s.C[ci]['tag'] or all(capF[r]+D.get(sig(j,i),0)>=m-1 for r,i in enumerate(miss)):
                        lev=math.ceil(sum(D.values())/s.Dm)
                        if lev>L: continue
                        v=lamL.get(ci,0.0); row=s.off[g]+code
                        if v>T[row,lev]: T[row,lev]=v; A[row,lev]=ci
        return T,A
def mip_price_e1(j,types,C,lamL,lamQ,NW,Dm,tl=300):
    T0=len(types)
    cand=[c for c in range(len(C)) if j in C[c]['S']]; K=len(cand)
    noncl=set(ti for ti,(t,c) in enumerate(types) if c and t[0]!=t[2])
    rows=[];lo=[];hi=[]
    def add(r,l,h): rows.append(r); lo.append(l); hi.append(h)
    add(np.concatenate([np.ones(K),np.zeros(K)]),5,5)
    for a in range(K):
        r=np.zeros(2*K); r[a]=1; r[K+a]=-5; add(r,-np.inf,0)
        r=np.zeros(2*K); r[a]=1; r[K+a]=-1; add(r,0,np.inf)
    fv={i:np.array([C[c]['f'].get(i,0) for c in cand],float) for i in B}
    for a,c in enumerate(cand):
        if C[c]['tag']: continue
        for i,d in C[c]['D'].items():
            need=C[c]['m']-1-d
            if need>0:
                r=np.concatenate([fv[i],np.zeros(K)]); r[K+a]-=need; add(r,0,np.inf)
    r=np.zeros(2*K)
    for a,c in enumerate(cand): r[a]=math.ceil(sum(C[c]['D'].values())/Dm)+(1 if C[c]['ti']%T0 in noncl else 0)
    add(r,-np.inf,NW)
    for ti,(t,cn) in enumerate(types):
        if cn and cn<5:
            r=np.zeros(2*K)
            for a,c in enumerate(cand):
                if C[c]['ti']%T0==ti: r[a]=1
            if r.any(): add(r,-np.inf,cn)
    for tg in (1,2):
        r=np.zeros(2*K)
        for a,c in enumerate(cand):
            if C[c]['tag']==tg: r[a]=1
        if r.any(): add(r,-np.inf,1)
    obj=np.concatenate([-np.array([lamL.get(c,0) for c in cand]),np.zeros(K)])
    res=milp(obj,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=np.ones(2*K),
             bounds=Bounds(np.zeros(2*K),np.concatenate([5*np.ones(K),np.ones(K)])),options={'time_limit':tl,'mip_rel_gap':0})
    if res.x is None: return None,None,(False,-np.inf)
    z=np.round(res.x[:K]).astype(int); pat=tuple(sorted(sum(([cand[a]]*z[a] for a in range(K) if z[a]),[])))
    return res.fun-lamQ,pat,(res.status==0,getattr(res,'mip_dual_bound',res.fun)-lamQ)
def lp_e1(p,maxit=400,verbose=False,topk=200,R=2):
    types,types_e,C,rows,rhs,kind,META=build_e1(p); nc=len(C); T0=len(types)
    cnt={ti:c for ti,(t,c) in enumerate(types)}; vub=[cnt[C[c]['ti']%T0] for c in range(nc)]
    t0=time.time(); PR=E1Pricer(types,types_e,C,R=R)
    if verbose: print('  classes',nc,'geometries',PR.G,'heur multisets',PR.nms,'NW',PR.NW,'%.0fs'%(time.time()-t0),flush=True)
    eq=[r for r in range(len(rows)) if kind[r]=='eq']; ub=[r for r in range(len(rows)) if kind[r]=='ub']; ep={r:t for t,r in enumerate(eq)}
    def mat(rs):
        d=[];ri=[];ci=[]
        for t,r in enumerate(rs):
            for c,v in rows[r].items(): d.append(v); ri.append(t); ci.append(c)
        return csr_matrix((d,(ri,ci)),shape=(len(rs),nc))
    Aeq0=mat(eq); Aub0=mat(ub); ne=len(eq); nu=len(ub)
    beq=np.array([rhs[r] for r in eq],float); bub=np.array([rhs[r] for r in ub],float)
    cols=[]; colset=set(); exact=False
    for it in range(maxit):
        ri=[];ci=[]
        for t,(j,pat) in enumerate(cols):
            for c in pat: ri.append(ep[META[('L',j,c)]]); ci.append(t)
            ri.append(ep[META[('Q',j)]]); ci.append(t)
        E=csr_matrix((np.ones(len(ri)),(ri,ci)),shape=(ne,len(cols)))
        Aeq=hstack([Aeq0,csr_matrix(np.eye(ne)),-csr_matrix(np.eye(ne)),E]).tocsr()
        Aub=hstack([Aub0,csr_matrix((nu,2*ne+len(cols)))]).tocsr()
        cost=np.concatenate([np.zeros(nc),np.ones(2*ne),np.zeros(len(cols))])
        res=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=[(0,u) for u in vub]+[(0,None)]*(2*ne)+[(0,25)]*len(cols),method='highs')
        if res.status!=0: return 'lperr',it,None
        if res.fun<1e-7: return 'feasible',it,res
        lam=res.eqlin.marginals; new=[]; minrc=0; allopt=True
        for j in B:
            lamL={c:lam[ep[META[('L',j,c)]]] for c in range(nc) if ('L',j,c) in META}; lQ=lam[ep[META[('Q',j)]]]
            if not exact: rc,pats=PR.price(j,lamL,lQ,topk)
            else:
                rc,pat,(opt,bnd)=mip_price_e1(j,types,C,lamL,lQ,PR.NW,PR.Dm)
                pats=[pat] if (pat is not None and rc<-1e-7) else []
                if not opt and bnd<-1e-7: allopt=False
            minrc=min(minrc,rc if rc is not None else 0)
            for pat in pats:
                if (j,pat) not in colset: new.append((j,pat)); colset.add((j,pat))
        if verbose: print('  it',it,'exact' if exact else 'heur','phase1 %.6f'%res.fun,'cols',len(cols),'new',len(new),'minrc %.3g'%minrc,'%.0fs'%(time.time()-t0),flush=True)
        if not new:
            if not exact: exact=True; continue
            return ('infeasible' if allopt else 'stalled'),it,(res,cols)
        cols+=new; exact=False
    return 'maxit',maxit,None
if __name__=='__main__':
    sys.path.insert(0,'../r21')
    from g6_enum import key
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); KP={key(p):p for p in P}
    V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
    sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==0 and KP[k]['e']==1]
    idx=[int(x) for x in sys.argv[1:] if x[0]!='-'] or range(len(sel))
    for n in idx:
        p=sel[n]; t=time.time(); st,it,_=lp_e1(p,verbose='-v' in sys.argv)
        print(n,st,it,'%.0fs'%(time.time()-t),p['n222'],p['types'],flush=True)
