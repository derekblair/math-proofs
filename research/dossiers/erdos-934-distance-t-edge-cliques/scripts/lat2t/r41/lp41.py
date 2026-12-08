# Round 41: the pair LP as ONE compact LP (no column generation), with neighbour labels refined incrementally.
# Same per-root facts as r38/lp38p.py and r38/cg39.py, but the per-profile neighbour vectors y[p,.] are aggregated over
# GROUPS: profiles with the same label and the same local-row data (c6, Xlo, Xhi, e=0?, R, D4, D1 as used). The local rows are
# homogeneous and identical inside a group, so sum_{p in g} y[p,.] satisfies them with Lambda_g = sum_{p in g} pi_p, and any
# group solution splits back proportionally: the aggregated LP has exactly the same optimum (an exact reformulation).
#   vars: pi_p (all 182,513 profiles), y[g,L] >= 0.
#   rows: duality + normalisation (pi), aggregated 7LP/6fwd/6rev/3Bagg/S3agg (pi) >= 0;
#         per group: sum_L y = 6 Lam;  (2c6+Xlo) Lam <= sum c6(L) y <= (2c6+Xhi) Lam;
#                    e(g)=0: sum e(L) y = R Lam;  [n4 in labels] sum n4(L) y >= D4 Lam;  [n1 in labels] sum n1(L) y >= D1 Lam;
#         symmetry: for labels a<b: sum_{g: lab a} y[g,b] = sum_{g: lab b} y[g,a].
# LABELS env: comma list from c6,e,n4,n1 (c6 and e always). SPLIT env: profile roster ids that get their own exact label.
import sys, os, time, pickle, numpy as np
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','r38'))
src=open('lp38.py').read(); src=src[:src.index("G=np.array(rows,dtype=float)")]
sys.argv=[sys.argv[0]]; exec(src)
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
F=set(os.environ.get('LABELS','c6,e').split(','))|{'c6','e'}
SPLIT=set(int(a) for a in os.environ.get('SPLIT','').split(',') if a)
# round 43: HSPLIT=1 -> every cp2=2 column is split by its anchor overlap h = |A1 cap A2| in {0,1,2} (board _29-_32), keeping only
# the h whose anchor rep is not IP-infeasible (r43/hsplit43.py, /var/tmp/e934/r43_hfeas.pkl; missing entry = all h).
# Duality / aggregated rows / Mub are identical on the copies (pi_p = sum over its h columns). Labels gain h (-1 if cp2 != 2).
HSPLIT=os.environ.get('HSPLIT')=='1'; HH=[-1]*len(idx); HKILL=set()
if HSPLIT:
    HF=pickle.load(open('/var/tmp/e934/r43_hfeas.pkl','rb')) if os.path.exists('/var/tmp/e934/r43_hfeas.pkl') else {}
    J=[];HH=[]
    for j,i in enumerate(idx):
        if P[i]['cp2']==2:
            hs=HF.get(i,[0,1,2])
            if not hs: HKILL.add(int(i)); hs=[0]
            for h in hs: J.append(j); HH.append(h)
        else: J.append(j); HH.append(-1)
    idx=[idx[j] for j in J]; TC=[TC[j] for j in J]; mu=np.array([mu[j] for j in J]); A=A.tocsc()[:,J].tolil()
    rows=[[r[j] for j in J] for r in rows]
    print("HSPLIT columns",len(J),"cp2=2 profiles with no feasible h (killed per root):",len(HKILL),flush=True)
n=len(idx)
# round 51/52: STRICT[k] means the current mu[k] is backed by a RECORDED kill (KREC[k]); stage-1 values (M1, M1^h) are not strict.
# Round 52 (board _107/_109): strictness comes only from a kill record, never from float comparisons or source order.
#   KILL0 : ST=='killed' with record (file sha, survivor position j, 'killed') in r23_s2e15 / r24_s2f15; mu = 0 (Lemma 52.1).
#   R38   : legacy r38_mub.pkl has no kill record -> by default (LEGACY_R38 unset) its -s is NOT used; mu = 0 as KILL0.
#   MUBPOS: strict only if v[0] < v[1] == float(pinned M1) (so hi was tested, sharpen42) ; record (sha, i, v).
#   MUBNEG: only from files carrying __fp__; record (sha, fp, i, v) with v[0] = -s an observed kill (neg49).
import hashlib as _hl
from fractions import Fraction as _Fr
def _sha(f): return _hl.sha256(open(f,'rb').read()).hexdigest()
_F2E='/var/tmp/e934/r23_s2e15.pkl'; _F2F='/var/tmp/e934/r24_s2f15.pkl'; _SH={_F2E:_sha(_F2E),_F2F:_sha(_F2F)}
_R0={}
_s2r=pickle.load(open(_F2E,'rb')); _s2r=_s2r[1] if isinstance(_s2r,tuple) else _s2r
for j,st in _s2r:
    if st=='killed': _R0[surv1[j]]=('KILL0',_F2E,_SH[_F2E],int(j),'killed')
_s3r=pickle.load(open(_F2F,'rb')); _s3r=_s3r[1] if isinstance(_s3r,tuple) else _s3r
for j,st in _s3r:
    if st=='killed' and surv1[j] not in _R0: _R0[surv1[j]]=('KILL0',_F2F,_SH[_F2F],int(j),'killed')
assert set(_R0)=={i for i,v in ST.items() if v=='killed'}, 'ST roster != recorded kills'
LEG=os.environ.get('LEGACY_R38')=='1'
STRICT=np.zeros(n,bool); MUQ=[];PROV=[];KREC=[None]*n
for k,i in enumerate(idx):
    i=int(i)
    if i in _R0:
        if LEG and MUB.get(i) is not None: q,pv=_Fr(int(MUB[i])),'R38'
        else: q,pv=_Fr(0),'KILL0'; mu[k]=0.0
        STRICT[k]=True; KREC[k]=_R0[i]
    else: q,pv=_Fr(M1[i]),'M1'
    assert float(q)==float(mu[k]), ('base mu mismatch',i); MUQ.append(q); PROV.append(pv)
print("kill-record roster",len(_R0),"columns",int(STRICT.sum()),"(LEGACY_R38=%s)"%LEG,flush=True)
if os.environ.get('MUBPOS') and os.path.exists(os.environ['MUBPOS']):
    SH=pickle.load(open(os.environ['MUBPOS'],'rb')); _shp=_sha(os.environ['MUBPOS']); pos={}; nsh=0
    for k,i in enumerate(idx): pos.setdefault(int(i),[]).append(k)
    for i,v in SH.items():
        if v[0]=='killed-at-0': continue
        tested=(v[0]<v[1]) and v[1]==float(M1[i]) and v[0]==int(v[0])
        for k in pos.get(i,[]):
            if tested and _Fr(int(v[0]))<MUQ[k]:
                mu[k]=float(v[0]); nsh+=1; STRICT[k]=True; MUQ[k]=_Fr(int(v[0])); PROV[k]='MUBPOS'; KREC[k]=('MUBPOS',os.environ['MUBPOS'],_shp,int(i),[float(a) for a in v])
    print("MUBPOS applied to",nsh,"columns (tested kills only)",flush=True)
if os.environ.get('HMUB') and HSPLIT:
    HM=pickle.load(open(os.environ['HMUB'],'rb')); nh=0
    for k,i in enumerate(idx):
        v=HM.get((int(i),int(HH[k])))
        if v is not None and _Fr(v)<MUQ[k]: mu[k]=float(v); nh+=1; STRICT[k]=False; MUQ[k]=_Fr(v); PROV[k]='HMUB'; KREC[k]=None
    print("HMUB applied to",nh,"columns",flush=True)
if os.environ.get('MUBNEG'):
    for fn in os.environ['MUBNEG'].split(','):
        NG=pickle.load(open(fn,'rb')); nn=0; assert '__fp__' in NG, fn+': no fingerprint'; _fs=_sha(fn)
        for k,i in enumerate(idx):
            v=NG.get(int(i))
            if v is not None and isinstance(v[0],int) and _Fr(v[0])<MUQ[k]:
                mu[k]=float(v[0]); nn+=1; STRICT[k]=True; MUQ[k]=_Fr(v[0]); PROV[k]='MUBNEG'; KREC[k]=('MUBNEG',fn,_fs,NG['__fp__'],int(i),list(v))
        print("MUBNEG",fn,"applied to",nn,"columns",flush=True)
EXACT=np.array([bool(STRICT[k]) and KREC[k] is not None and MUQ[k].denominator==1 and MUQ[k]<=0 for k in range(n)])
c6=np.array([P[i]['cp2']+3*P[i]['cp3'] for i in idx]); ee=np.array([P[i]['e'] for i in idx])
def nm(c,m): return sum(v for t,v in c.items() if t[1]==m)
n4=np.array([nm(c,4) for c in TC]); n1=np.array([nm(c,1) for c in TC])
def labf(j):   # label "value vector" (c6,e,n4,n1) restricted to F; split profiles get their own label
    base=(int(c6[j]),int(ee[j]),int(n4[j]) if 'n4' in F else None,int(n1[j]) if 'n1' in F else None)
    if HSPLIT: base=base+(int(HH[j]),)
    return ('P',int(idx[j]))+base if int(idx[j]) in SPLIT else ('L',-1)+base
LABS=[labf(j) for j in range(n)]; LSET=sorted(set(LABS),key=str); LI={L:k for k,L in enumerate(LSET)}; nL=len(LSET)
Lc6=[L[2] for L in LSET]; Le=[L[3] for L in LSET]; Ln4=[L[4] for L in LSET]; Ln1=[L[5] for L in LSET]
Xlo=[csum(P[i],0) for i in idx]; Xhi=[csum(P[i],1)+3*comb(P[i]['e'],2)+comb(P[i]['cp2']+P[i]['cp3'],2)+comb(P[i]['cp3'],2) for i in idx]
Rv=[R(c) for c in TC]
D4=[sum(v*(6-t[0]) for t,v in c.items() if t[1]==2) for c in TC]; D1=[sum(v*(6-t[0]) for t,v in c.items() if t[1]==5) for c in TC]
def gk(j):
    e0=ee[j]==0
    return (LI[LABS[j]],int(c6[j]),Xlo[j],Xhi[j],e0,Rv[j] if e0 else 0,D4[j] if (e0 and 'n4' in F) else 0,D1[j] if (e0 and 'n1' in F) else 0)
NB43=os.environ.get('NB43')=='1'
def Pc6(c):   # P = cp2 + 2cp3 from the label's c6 = cp2 + 3cp3 (cp2 <= 2, cp3 <= 1, never both)
    return {0:0,1:1,2:2,3:2}[c]
LP_=[Pc6(c) for c in Lc6]
NB=[2*P[i]['cp2']+6*P[i]['cp3']+sum(n*(t[2]-t[0]) for t,n in c.items()) for i,c in zip(idx,TC)]
groups={}
for j in range(n): groups.setdefault(gk(j),[]).append(j)
G=list(groups); ngp=len(groups)
print("labels",sorted(F),"split",len(SPLIT),"nL",nL,"groups",ngp,"y vars",ngp*nL,flush=True)
NV=n+ngp*nL
def yv(g,L): return n+g*nL+L
ri=[];ci=[];vv=[];lo=[];hi=[]; r=[0]
def addrow(cols,vals,l,h):
    k=r[0]; ri.extend([k]*len(cols)); ci.extend(cols); vv.extend(vals); lo.append(l); hi.append(h); r[0]+=1
Acsr=A.tocsr()
for rr in range(Acsr.shape[0]):
    st,en=Acsr.indptr[rr],Acsr.indptr[rr+1]; addrow(Acsr.indices[st:en].tolist(),Acsr.data[st:en].tolist(),b[rr],b[rr])
for k in range(len(rows)):
    nzj=[j for j in range(n) if rows[k][j]]; addrow(nzj,[float(rows[k][j]) for j in nzj],0,np.inf)
allL=list(range(nL))
Lh_g=[LSET[key_[0]][6] if HSPLIT else -1 for key_ in G]
for g,key_ in enumerate(G):
    js=groups[key_]; la,c6g,xl,xh,e0,Rg,D4g,D1g=key_
    yc=[yv(g,L) for L in allL]
    addrow(yc+js,[1.0]*nL+[-6.0]*len(js),0,0)
    c6c=[yv(g,L) for L in allL if Lc6[L]]; c6w=[float(Lc6[L]) for L in allL if Lc6[L]]
    addrow(c6c+js,c6w+[-(2*c6g+xl)]*len(js),0,np.inf); addrow(c6c+js,c6w+[-(2*c6g+xh)]*len(js),-np.inf,0)
    if HSPLIT:  # round 43 neighbour rows from board _30 (re-derived _32): labels carry c6 and h
        if c6g==2 and Lh_g[g]>=0:
            hg=Lh_g[g]
            addrow([yv(g,L) for L in allL if Lc6[L]>=1]+js,[1.0]*sum(1 for L in allL if Lc6[L]>=1)+[-float(4-hg)]*len(js),0,np.inf)
            if hg: addrow([yv(g,L) for L in allL if Lc6[L]>=2]+js,[1.0]*sum(1 for L in allL if Lc6[L]>=2)+[-float(hg)]*len(js),0,np.inf)
        if c6g==2 and Lh_g[g]>=1 and os.environ.get('SP44')=='1':
            # round 44 shared-path rows (Lemma 44.1): the two 6-cycles of a cp2=2 root v meet in a path of length l in {0..3}.
            # h=1: v is an endpoint and its neighbour on the shared path is cp2=2 with h in {1,2} (l=1: h=1; l=2: interior h=2).
            # h=2: v is an interior vertex; its two path-neighbours are endpoints (cp2=2, h=1) when l=2, or one cp3 endpoint and
            #      one interior (h=2) when l=3 (theta):  #nb(c6=2,h=1) + 2 #nb(c6=3) >= 2.
            if Lh_g[g]==1:
                cl=[L for L in allL if Lc6[L]==2 and LSET[L][6] in (1,2)]
                addrow([yv(g,L) for L in cl]+js,[1.0]*len(cl)+[-1.0]*len(js),0,np.inf)
            else:
                cl=[L for L in allL if (Lc6[L]==2 and LSET[L][6]==1)]; c3=[L for L in allL if Lc6[L]==3]
                addrow([yv(g,L) for L in cl+c3]+js,[1.0]*len(cl)+[2.0]*len(c3)+[-2.0]*len(js),0,np.inf)
        if c6g==3:
            cl=[L for L in allL if Lc6[L]==2 and LSET[L][6]==2]
            addrow([yv(g,L) for L in cl]+js,[1.0]*len(cl)+[-3.0]*len(js),0,np.inf)
        if c6g==1:
            cl=[L for L in allL if Lc6[L]>=1]
            addrow([yv(g,L) for L in cl]+js,[1.0]*len(cl)+[-2.0]*len(js),0,np.inf)
    if NB43:   # round 43: summed R9 (Lemma 43.1) over the 6 branches: sum_i P(u_i) >= 2cp2 + 6cp3 + sum_x (w_x - k_x), P = cp2+2cp3 of the label
        addrow([yv(g,L) for L in allL if LP_[L]]+js,[float(LP_[L]) for L in allL if LP_[L]]+[-float(NB[j]) for j in js],0,np.inf)
    if e0:
        addrow([yv(g,L) for L in allL if Le[L]]+js,[float(Le[L]) for L in allL if Le[L]]+[-float(Rg)]*len(js),0,0)
        if 'n4' in F: addrow([yv(g,L) for L in allL if Ln4[L]]+js,[float(Ln4[L]) for L in allL if Ln4[L]]+[-float(D4g)]*len(js),0,np.inf)
        if 'n1' in F: addrow([yv(g,L) for L in allL if Ln1[L]]+js,[float(Ln1[L]) for L in allL if Ln1[L]]+[-float(D1g)]*len(js),0,np.inf)
if HSPLIT:   # global row from board _29 (re-derived _32): A_h = #cp2=2 roots with overlap h, B = #cp3=1 roots: 3B <= A2 <= 3B + A1/2
    jA={h:[j for j in range(n) if P[idx[j]]['cp2']==2 and HH[j]==h] for h in (0,1,2)}; jB=[j for j in range(n) if P[idx[j]]['cp3']==1]
    addrow(jA[2]+jB,[1.0]*len(jA[2])+[-3.0]*len(jB),0,np.inf)
    addrow(jA[2]+jB+jA[1],[-1.0]*len(jA[2])+[3.0]*len(jB)+[0.5]*len(jA[1]),0,np.inf)
if os.environ.get('DEFECT'):   # round 45 EXPLORATORY (conditional on the board _42-_51 dual argument, NOT proved here):
    # mu(positive columns other than the good column (GOODID, h=1)) >= c * mu(all positive columns)
    cD=float(os.environ['DEFECT']); gid=int(os.environ.get('GOODID','275989'))
    pos=[j for j in range(n) if c6[j]>=1]; good=[j for j in pos if int(idx[j])==gid and HH[j]==1]
    addrow(pos,[(0.0 if j in good else 1.0)-cD for j in pos],0,np.inf)
    print("DEFECT row (exploratory) c =",cD,"good columns",len(good),flush=True)
if os.environ.get('ROW61'):   # round 45: board _61 row, CONDITIONAL (see LOG 45.4 for its exact dependencies)
    #   Cplus <= K (Cplus + E_Apos - 4A),  A = mass of (GOODID, h=1) roots, Cplus = mass of c6>=1 roots,
    #   E_Apos = directed incidences (v in A, u positive) = sum over A's groups of y[g, c6(L)>=1].  K = 90 (_59/_61).
    K61=float(os.environ['ROW61']); gid=int(os.environ.get('GOODID','275989'))
    assert gid in SPLIT, 'ROW61 needs SPLIT to contain GOODID so its groups are pure'
    pos=[j for j in range(n) if c6[j]>=1]; Aj=[j for j in pos if int(idx[j])==gid and HH[j]==1]
    gA=[g for g,key_ in enumerate(G) if all(j in Aj for j in groups[key_]) and any(j in Aj for j in groups[key_])]
    assert sorted(j for g in gA for j in groups[G[g]])==sorted(Aj)
    cols=[]; vals=[]
    for j in pos: cols.append(j); vals.append((K61-1.0)-(4.0*K61 if j in Aj else 0.0))
    for g in gA:
        for L in allL:
            if Lc6[L]>=1: cols.append(yv(g,L)); vals.append(K61)
    addrow(cols,vals,0,np.inf)
    print("ROW61 (CONDITIONAL) K =",K61,"A columns",len(Aj),"A groups",len(gA),flush=True)
if os.environ.get('ROW9048'):   # round 46: board _67/_68/_71 refinement, CONDITIONAL (_53/_56, _66/_69, _70/_71, roster (i)/(ii)):
    #   Cplus <= Ks (Cplus - H1) + Kh (H1 - A + E_Apos - 3A),  H1 = mass of c6=2, h=1 roots (structural h1), Ks=90, Kh=48.
    Ks,Kh=[float(t) for t in os.environ['ROW9048'].split(',')]; gid=int(os.environ.get('GOODID','275989'))
    assert gid in SPLIT
    pos=[j for j in range(n) if c6[j]>=1]; Aj=set(j for j in pos if int(idx[j])==gid and HH[j]==1)
    H1j=set(j for j in pos if c6[j]==2 and HH[j]==1)
    gA=[g for g,key_ in enumerate(G) if groups[key_] and all(j in Aj for j in groups[key_])]
    cols=[];vals=[]
    for j in pos: cols.append(j); vals.append(Ks-1.0-(Ks-Kh if j in H1j else 0.0)-(4*Kh if j in Aj else 0.0))
    for g in gA:
        for L in allL:
            if Lc6[L]>=1: cols.append(yv(g,L)); vals.append(Kh)
    addrow(cols,vals,0,np.inf)
    print("ROW9048 (CONDITIONAL)",Ks,Kh,"A",len(Aj),"H1",len(H1j),flush=True)
byl={}
for g,key_ in enumerate(G): byl.setdefault(key_[0],[]).append(g)
nsym=0
for a in range(nL):
    for bb in range(a+1,nL):
        ga=byl.get(a,[]); gb=byl.get(bb,[])
        if not ga and not gb: continue
        addrow([yv(g,bb) for g in ga]+[yv(g,a) for g in gb],[1.0]*len(ga)+[-1.0]*len(gb),0,0); nsym+=1
M=coo_matrix((vv,(ri,ci)),shape=(r[0],NV)).tocsr(); lo=np.array(lo); hi=np.array(hi); del ri,ci,vv
print("LP rows",M.shape[0],"cols",NV,"nnz",M.nnz,"sym rows",nsym,flush=True)
c=np.zeros(NV); c[:n]=-mu
if os.environ.get('PERTURB'):   # round 51: raise mu by delta on every column whose mu is not an exact kill-based integer (strict & integer & <=0)
    _d=float(os.environ['PERTURB']); _ex=EXACT
    c[:n][~_ex]-=_d; print("PERTURB delta",_d,"on",int((~_ex).sum()),"columns",flush=True)
EXCL=set(int(a) for a in os.environ.get('EXCL','').split(',') if a)   # exploratory only: what-if a profile were killed per root
# round 43: KILLFILE = json {roster id: verdict}; ids with verdict 'killed' are per-root kills (R9/R10 IP, r43/loop43.py), excluded like EXCL
if os.environ.get('KILLFILE') and os.path.exists(os.environ['KILLFILE']):
    import json as _j; KD=_j.load(open(os.environ['KILLFILE'])); KS={int(k) for k,v in KD.items() if v=='killed'}
    print("KILLFILE per-root kills applied:",len(KS),flush=True); EXCL=EXCL|KS
# round 43: TYPEX=1 -> per-root type exclusions (r43/typex43.py: Lemma 43.1 on a single N4 vertex, plus pointwise transposes)
if os.environ.get('TYPEX')=='1':
    TX=set(pickle.load(open('/var/tmp/e934/r43_typex.pkl','rb'))['kill']); nx_=sum(1 for i in idx if i in TX)
    print("TYPEX per-root type exclusions applied:",nx_,flush=True); EXCL=EXCL|TX
EXCL=EXCL|HKILL
xb=[(0,0) if int(idx[j]) in EXCL else (0,None) for j in range(n)]+[(0,None)]*(NV-n)
if os.environ.get('NONSTRICT')=='1':   # round 51: restricted LP over non-strict columns only (every strict column forced to 0)
    xb=[(0,0) if STRICT[j] else xb[j] for j in range(n)]+xb[n:]
    print("NONSTRICT: strict columns zeroed",int(STRICT.sum()),"of",n,"; non-strict mu>=0:",int(((~STRICT)&(mu>=0)).sum()),flush=True)
if EXCL: print("WHAT-IF excluded",sorted(EXCL),flush=True)
eq=(lo==hi); ub_=np.isfinite(hi)&~eq; lb_=np.isfinite(lo)&~eq
from scipy.sparse import vstack as svstack
t0=time.time()
res=linprog(c,A_eq=M[eq],b_eq=lo[eq],A_ub=svstack([M[ub_],-M[lb_]]).tocsr(),b_ub=np.concatenate([hi[ub_],-lo[lb_]]),bounds=xb,method=os.environ.get('METHOD','highs-ipm'))
print("status",res.status,res.message,"%.0fs"%(time.time()-t0),flush=True)
if res.status==0:
    print("PAIR41 [%s split=%d] max sum pi Mub = %.4f"%(','.join(sorted(F)),len(SPLIT),-res.fun),flush=True)
    x=res.x[:n]; sup=sorted([(x[j],j) for j in range(n) if x[j]>1e-9],reverse=True)
    for w,j in sup[:20]:
        i=idx[j]; p=P[i]; print("  %.4f Mub %.1f"%(w,mu[j]),i,(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],'lab',LABS[j][2:],flush=True)
    print("SUPPORT_MUPOS",",".join(str(idx[j]) for w,j in sup if mu[j]>0))
    print("SUPPORT_C6POS",','.join(str(idx[j]) for w,j in sup if c6[j]>=1))
    tag=os.environ.get('TAG','x')
    if os.environ.get('DUMPLP'):   # round 51: everything an exact dual check needs
        pickle.dump(dict(M=M.tocsr(),lo=lo,hi=hi,c=c,xb=xb,n=n,NV=NV,nL=nL,ngp=ngp,groups=[groups[k] for k in G],idx=idx,hh=HH,mu=mu,strict=STRICT,muq=MUQ,prov=PROV,krec=KREC,exact=EXACT,
                         yeq=res.eqlin.marginals,yub=res.ineqlin.marginals,eq=eq,ub_=ub_,lb_=lb_,obj=-res.fun),open(os.environ['DUMPLP'],'wb'))
    pickle.dump(dict(F=sorted(F),split=sorted(SPLIT),obj=-res.fun,x=res.x[:n],idx=idx,xall=res.x,G=G,LSET=LSET,HH=HH,nL=nL,yeq=res.eqlin.marginals,yub=res.ineqlin.marginals,mu=mu,strict=STRICT),open('/var/tmp/e934/r41_lp_%s.pkl'%tag,'wb'))
