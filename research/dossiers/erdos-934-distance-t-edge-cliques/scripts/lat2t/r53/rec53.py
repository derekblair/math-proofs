# Round 53: stage2e/2f KILL RECORDER (original code path: r23/g6_stage2e|2f helpers), emitting a per-kill certificate JSON.
# Same search as g6_stage2f.stage2f / g6_stage2e.stage2e (kind='s2f'|'s2e'), at ell = lhs + s. For every outer tuple
# (part, placement, Lt, spots, wch, t) that passes the window test, the B-tree is recorded IF it is nontrivial
# (not killed at its root). Tree code: 'u' ub None or < th2;  'p' partial_ok fails;  'c' contrasts/leaf_ok fail at depth 6;
# 'x' no admissible b at depth 6 (exists/leaf search fails);  [children for bj = lo_j .. hi_j] otherwise.
# Header: profile, kind, s, ell, LB0, the sqlo(LB0) value used, resid, other, Neps (stage-1 quantities, cited), fmax, Cmax, beta.
import sys,os,json,itertools
HERE=os.path.dirname(os.path.abspath(__file__))
for d in ('r21','r22','r23'): sys.path.insert(0,os.path.join(HERE,'..',d))
from fractions import Fraction as F
import g6_stage2f as S2F, g6_stage2e as S2E
from g6_stage1 import sqlo, sqhi, Neps
from exactdeg import exists
from balance23 import partial_ok, bal_params, Mrange, leaf_ok, windows, contrast_ranges as cr23, contrasts_ok
from g6_stage2 import parts, placements, maxsumsq, minsumR2, PAIRS, INC
def record(p,x,ell,kind,fmax=3,Cmax=2,beta=15,node_cap=3*10**6):
    M=S2F if kind=='s2f' else S2E
    s=M.setup(p,fmax); n4=s['n4']; v2w=s['v2w']; n2=len(v2w)
    K=sqlo(x['LB0'])-s['resid']-s['other']-Neps(p,Cmax)
    hdr=dict(kind=kind,ell=str(ell),LB0=str(x['LB0']),sqlo_LB0=str(sqlo(x['LB0'])),resid=str(s['resid']),other=str(s['other']),
             Neps=str(Neps(p,Cmax)),fmax=fmax,Cmax=Cmax,beta=beta)
    if ell<0: return dict(hdr,verdict='killed-s1',trees={})
    theta=K-sqhi(max(ell,0))
    if theta<=0: return None
    th2=theta*theta; special=[ws for ws in v2w if ws!=[(1,1)]]
    p['_Cmax']=Cmax; BP=bal_params(p,fmax,Cmax); CR=cr23(p,BP)
    trees={}; nodes=[0]; ntup=[0]
    for part in parts(n2):
        if len(part)>15: continue
        for pl in placements(part):
            a=[pl.get(q,0) for q in range(15)]; occ=[q for q in range(15) if a[q]]
            A=[sum(a[q] for q in INC[i]) for i in range(6)]
            LT=M.Ltuples([a[q] for q in occ],s['Vtot'],s['Dl4'])
            for Lt in LT:
             L=[0]*15
             for q,l in zip(occ,Lt): L[q]=l
             if sum(L)>n4: continue
             BL=[sum(L[q] for q in INC[i]) for i in range(6)]
             for spots in itertools.product(occ,repeat=len(special)):
                 if any(spots.count(q)>a[q] for q in occ): continue
                 for wch in itertools.product(*special):
                     alpha=list(a)
                     for q,(fa,fb) in zip(spots,wch): alpha[q]+=fa*fb-1
                     Aw=[sum(alpha[q] for q in INC[i]) for i in range(6)]; S=sum(alpha)+n4
                     for t in Mrange(BP):
                         wl,wh=windows(A,BP,t)
                         lo=[max(BL[i],wl[i],0) for i in range(6)]; hi=[min(wh[i],n4) for i in range(6)]
                         if any(l>h for l,h in zip(lo,hi)) or sum(lo)>2*n4 or sum(hi)<2*n4: continue
                         ntup[0]+=1
                         def ub(fixed):
                             cap=[fixed[i] if i<len(fixed) else hi[i] for i in range(6)]
                             capQ=[min(cap[i],cap[j]) for i,j in PAIRS]
                             if any(L[q]>capQ[q] for q in range(15)): return None
                             c2=maxsumsq(alpha,L,capQ,n4)
                             if c2 is None: return None
                             j=len(fixed); rem=2*n4-sum(fixed); fr=sum((Aw[i]+fixed[i])**2 for i in range(j))
                             if j<6:
                                 r=minsumR2(Aw[j:]+[0]*j,lo[j:]+[0]*j,hi[j:]+[0]*j,rem)
                                 if r is None: return None
                                 fr+=r
                             elif rem!=0: return None
                             return 2*c2-F(fr,2)+F(S*S,5)
                         def rec(fixed):
                             nodes[0]+=1
                             if nodes[0]>node_cap: raise TimeoutError
                             if fixed and not partial_ok([fixed[i]-A[i] for i in range(len(fixed))],BP,t): return 'p'
                             u=ub(fixed)
                             if u is None or u<th2: return 'u'
                             if len(fixed)==6:
                                 z=[fixed[i]-A[i] for i in range(6)]
                                 if not contrasts_ok(z,CR) or not leaf_ok(z,BP,[t]): return 'c'
                                 fr6=sum((Aw[i]+fixed[i])**2 for i in range(6)); need=(th2+F(fr6,2)-F(S*S,5))/2
                                 def leaf(cur):
                                     bb=exists.bs
                                     if kind=='s2f':
                                         tau=S2F.joint_tau([a[q] for q in occ],[bb[q] for q in occ],s['Vtot'],s['Dl4'])
                                         if tau is None: return False
                                     else:
                                         tau=0
                                         for q in occ:
                                             eQ=max(0,4*a[q]-s['Vtot']); mQ=min(max(0,eQ-bb[q]-s['Dl4']),a[q]*(a[q]-1)//2)
                                             if mQ>0: tau+=max(0,-(-(mQ*(4*mQ-a[q]*a[q]))//(3*a[q])))
                                     l2=ell-beta*tau
                                     if l2<0: return False
                                     th=K-sqhi(l2)
                                     if th<=0: return True
                                     return 2*cur-F(fr6,2)+F(S*S,5)>=th*th
                                 if exists(alpha,L,fixed,need,leaf=leaf): raise RuntimeError('survivor leaf: not a kill')
                                 return 'x'
                             j=len(fixed); return [rec(fixed+[bj]) for bj in range(lo[j],hi[j]+1)]
                         tr=rec([])
                         if isinstance(tr,list):
                             key=json.dumps([list(part),sorted(pl.items()),list(Lt),list(spots),[list(w) for w in wch],t])
                             trees[key]=tr
    return dict(hdr,verdict='killed',trees=trees,stats=dict(window_tuples=ntup[0],nodes=nodes[0],recorded=len(trees)))
