# Round 37 PROVER: depth-first B&B on the vmodel37 rows (HiGHS LPs via scipy), writing a JSON tree whose leaves carry
# rational Farkas multipliers from the phase-1 duals. Each leaf is re-checked exactly (verify37.leaf_ok) before it is kept.
# Usage: prove37.py group i0 i1 nodecap   -> /var/tmp/e934/r37/certs/<group>_<i>.json.gz
import sys, json, gzip, os, time, math, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, identity
from vmodel37 import model, anchor_reps, G1_REPS, avec_reps, bvec_reps, n3nf
from verify37 import leaf_ok, derive_cut
CUTS=int(os.environ.get('CUTS','0'))
if CUTS:
    sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','r39')); from gomory39 import gomory_cuts
OUT=os.environ.get('CERTDIR','/var/tmp/e934/r37/certs'); os.makedirs(OUT,exist_ok=True)
PRIO=dict(zip(os.environ.get('PRIO','znle'),range(4))); PRIO.setdefault('g',4)   # round 44: R13 auxiliaries branch last
def mats(rows,nv):
    eq=[k for k,r in enumerate(rows) if r[2] is not None]; ubr=[k for k,r in enumerate(rows) if r[2] is None]
    def M(ix):
        d=[];ri=[];ci=[]
        for a,k in enumerate(ix):
            for j,v in rows[k][1].items(): d.append(v);ri.append(a);ci.append(j)
        return csr_matrix((d,(ri,ci)),shape=(len(ix),nv))
    return eq,ubr,M(eq),M(ubr),np.array([rows[k][3] for k in eq],float),np.array([rows[k][3] for k in ubr],float)
def phase1(Ae,Au,be,bu,L,U):
    ne,nu=Ae.shape[0],Au.shape[0]; nv=Ae.shape[1]
    Aeq=hstack([Ae,identity(ne),-identity(ne),csr_matrix((ne,nu))]).tocsr()
    Aub=hstack([Au,csr_matrix((nu,2*ne)),-identity(nu)]).tocsr() if nu else None
    c=np.concatenate([np.zeros(nv),np.ones(2*ne+nu)])
    bnds=list(zip(L,U))+[(0,None)]*(2*ne+nu)
    r=linprog(c,A_eq=Aeq,b_eq=be,A_ub=Aub,b_ub=bu if nu else None,bounds=bnds,method='highs-ds')
    return r
def cert_from(r,eq,ubr,rows,L,U):
    ye=-r.eqlin.marginals; yu=-r.ineqlin.marginals if len(ubr) else []
    for den in (10**4,10**6,10**9):
        y={}
        for k,v in zip(eq,ye):
            if abs(v)>1e-12: y[k]=Fr(v).limit_denominator(den)
        for k,v in zip(ubr,yu):
            if v>1e-12: y[k]=Fr(v).limit_denominator(den)
        ys={str(k):str(v) for k,v in y.items() if v}
        if leaf_ok(rows,L,U,ys): return ys
    return None
SB=(os.environ.get('SB') if os.environ.get('SB') in ('g','g1','ga','gb') else os.environ.get('SB')=='1')
def prove(p,anc,cap,sbarg=None):
    keys,rows,ub,cls=model(p,anc,sb=(SB if sbarg is None else sbarg)); nv=len(keys); cutlist=[]
    rows=list(rows)
    for rnd in range(CUTS):                  # round 39: Gomory/CG root cuts (multipliers re-derived exactly by verify37.derive_cut)
        x,cs=gomory_cuts(rows,nv,ub,maxc=int(os.environ.get('MAXC','60')))
        if x is None or not cs: break
        for v,w,c in cs: rows.append(c); cutlist.append(w)
        print('   cut round',rnd,'added',len(cs),'max viol %.3f'%cs[0][0],flush=True)
    eq,ubr,Ae,Au,be,bu=mats(rows,nv)
    pr=np.array([PRIO[k[0]] for k in keys])
    root={}; stack=[([0]*nv,list(ub),root)]; nodes=0
    while stack:
        L,U,nd=stack.pop(); nodes+=1
        if nodes>cap: return None,('cap',nodes)
        r=phase1(Ae,Au,be,bu,L,U)
        if r.status!=0: return None,('lperr',r.status)
        if r.fun>1e-7:
            y=cert_from(r,eq,ubr,rows,L,U)
            if y is None: return None,('nocert',nodes)
            nd['y']=y; continue
        x=r.x[:nv]; fr=np.abs(x-np.round(x)); cand=np.nonzero(fr>1e-6)[0]
        if len(cand)==0: return None,('INTEGER-FEASIBLE',nodes)
        best=pr[cand].min(); cand=cand[pr[cand]==best]; j=int(cand[np.argmax(fr[cand])]); s=int(np.floor(x[j]))
        nd['v']=j; nd['s']=s; nd['L']={}; nd['R']={}
        U1=list(U); U1[j]=s; L2=list(L); L2[j]=s+1
        stack.append((L2,U,nd['R'])); stack.append((L,U1,nd['L']))
    return ({'cuts':cutlist,'tree':root} if cutlist else root),('ok',nodes)
if __name__=="__main__":
    grp=sys.argv[1]; i0,i1,cap=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    D=json.load(open('profiles37.json'))
    only=[int(a) for a in os.environ.get('ONLY','').split(',') if a]
    for i in (only or range(i0,min(i1,len(D[grp])))):
        f=os.path.join(OUT,'%s_%03d.json.gz'%(grp,i))
        if os.path.exists(f): continue
        p=D[grp][i]; reps,_=anchor_reps(p['cp2']); t0=time.time(); trees={}; info=[]
        jobs=[(json.dumps([list(map(list,rep)),list(q0)]),rep,('g1',q0)) for rep in reps for q0 in G1_REPS[p['cp2']]] if SB=='g1' else [(json.dumps(list(map(list,rep))),rep,None) for rep in reps]
        if SB=='gb':
            jobs=[(json.dumps([list(map(list,rep)),list(b0)]),rep,('gb',b0)) for rep in reps for b0 in bvec_reps(n3nf(p),p['cp2'])]
            print('  gb subproblems',len(jobs),flush=True)
        if SB=='ga':
            n2=p['n222']+sum(c for t,c in p['types'] if t[0]==2)
            jobs=[(json.dumps([list(map(list,rep)),list(a0)]),rep,('ga',a0)) for rep in reps for a0 in avec_reps(n2,p['cp2'])]
            print('  ga subproblems',len(jobs),flush=True)
        CONT=os.environ.get('CONT')=='1'   # round 42: keep going past a failed subproblem; per-subproblem partial certificates
        pf=f.replace('.json.gz','.partial.json.gz'); failed=[]
        if CONT and os.path.exists(pf):
            with gzip.open(pf,'rt') as fh: P0=json.load(fh)
            if P0.get('sb')==SB and (1 if P0.get('r43') is True else int(P0.get('r43') or 0))==int(os.environ.get('R43','0') or 0): trees=dict(P0['trees'])
            print('  resume: %d/%d subproblems already certified'%(len(trees),len(jobs)),flush=True)
        for kk,rep,sbarg in jobs:
            if kk in trees: continue
            tr,inf=prove(p,rep,cap,sbarg); info.append(inf)
            if tr is None:
                failed.append(kk)
                if not CONT: break
                continue
            trees[kk]=tr
            if CONT and len(trees)%20==0:
                with gzip.open(pf+'.tmp','wt') as fh: json.dump(dict(profile=p,trees=trees,sb=SB,r43=int(os.environ.get('R43','0') or 0)),fh)
                os.replace(pf+'.tmp',pf)
        if CONT:
            with gzip.open(pf+'.tmp','wt') as fh: json.dump(dict(profile=p,trees=trees,sb=SB,failed=failed,r43=int(os.environ.get('R43','0') or 0)),fh)
            os.replace(pf+'.tmp',pf)
        okk=len(trees)==len(jobs)
        print(grp,i,'CERT' if okk else 'FAIL','certified %d/%d'%(len(trees),len(jobs)),'failed',failed[:20],'%.0fs'%(time.time()-t0),flush=True)
        if okk:
            with gzip.open(f+'.tmp','wt') as fh: json.dump(dict(profile=p,trees=trees,sb=SB,**({'r43':int(os.environ['R43'])} if os.environ.get('R43') in ('1','2') else {})),fh)
            os.replace(f+'.tmp',f)   # atomic: a reader never sees a half-written file
