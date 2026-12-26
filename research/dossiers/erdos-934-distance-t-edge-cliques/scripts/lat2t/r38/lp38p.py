# (copied from lp38.py) Round 38: global LP over root-profile multiplicities pi (complete duality-alive list, any margin), with every per-root
# kill excluded, the summed margin as objective, and new aggregated neighbour rows:
#   (3B-agg) sum_{p: e=0} pi_p R_p <= 6 sum_p pi_p e_p          [Thm 3B at e(v)=0 roots; sum_v sum_{u~v} e(u) = 6 sum e]
#   (S3-agg) for m'=1..5: 6 sum_p pi_p n_{m=m'}(p) >= sum_{p:e=0} pi_p sum_x [m_x = 6-m'] (6-k_x)
#            [x in D_i (i not in S(x)) lies in N4(u_i) with m_{u_i}(x) = 6 - m_v(x), at e(v)=0, N5 empty]
# plus duality (Lemma 24.1), (7-LP), (6-LP fwd/rev) as in r28/lp28.py. max sum pi Mub < 0 would close 1299.
import pickle,sys,random,os,json,re,ast
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27'); sys.path.insert(0,'../r29')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from collections import Counter
from g6_enum import key
import thm29, itertools
from math import comb
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
s2=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb')); s2=s2[1] if isinstance(s2,tuple) else s2
ST={surv1[j]:st for j,st in s2}
s3=pickle.load(open('/var/tmp/e934/r24_s2f15.pkl','rb')); s3=s3[1] if isinstance(s3,tuple) else s3
for j,st in s3:
    if st=='killed': ST[surv1[j]]='killed'
V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
PERROOT={'FARKAS','HAND','HAND-T1','HAND-T2','IP','IP28','LPKILL'}
dead=set(k for k,v in V.items() if set(v)&PERROOT)
for f in ['/var/tmp/e934/r27_zrun.pkl','/var/tmp/e934/r27_zrunB.pkl','/var/tmp/e934/r28_gen28.pkl']:
    if os.path.exists(f): dead|=set(kk for kk,st in pickle.load(open(f,'rb')) if st=='killed')
def tall(p): return [(t,c) for t,c in [((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types']) if c]
def sig(p): return ((p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['n333'],tuple(sorted((tuple(t),c) for t,c in p['types'])))
# residual-44 keys; kills33; RESIDUAL_35 per-root lines
res44=[k for k,v in V.items() if not v]
Lk={key(P[i]):P[i] for i in alive}
def k33(p):
    T={t[:3]:c for t,c in tall(p)}
    return p['cp2']==p['cp3']==p['e']==0 and (
      (p['n222']==5 and T=={(2,2,2):5,(2,4,4):1,(3,5,5):1,(4,4,4):14,(3,3,3):p['n333']}) or
      (p['n222']==5 and T=={(2,2,2):5,(2,4,4):1,(3,4,4):2,(4,4,4):12,(4,5,5):1,(3,3,3):p['n333']}) or
      (p['n222']==4 and T=={(2,2,2):4,(2,3,3):1,(2,4,4):2,(4,4,4):12,(5,5,5):1,(3,3,3):p['n333']}))
lines=open('../../../notes/neon28/RESIDUAL_35.txt').read().strip().split('\n')
def psig(l):
    m=re.match(r"\[cp2=(\d+),cp3=(\d+),e=(\d+),lam2=(\d+)\] n111=(\d+) n222=(\d+) n333=(\d+) types=(.*)$",l.strip())
    g=m.groups(); return ((int(g[0]),int(g[1]),int(g[2]),int(g[3])),int(g[4]),int(g[5]),int(g[6]),tuple(sorted(ast.literal_eval(g[7]))))
LS=[psig(l) for l in lines]
r41=[k for k in res44 if not k33(Lk[k])]
bysig={}
for k in r41: bysig.setdefault(sig(Lk[k]),[]).append(k)
print("residual41",len(r41),"lines",len(LS),"matched",sum(1 for s in LS if s in bysig),"multi",sum(1 for s in LS if len(bysig.get(s,[]))>1),flush=True)
HANDLINES=[10,18,22,24,25,26,27,28,34,36,39]
for ln in HANDLINES: dead|=set(bysig[LS[ln-1]])
def prop4(p): return p['cp3']==0 and any(t[3]==2 and t[1]==1 for t,c in p['types'])
def starkill(p):
    n=p['n222']
    return p['cp2']==p['cp3']==p['e']==0 and p['n111']==0 and all(t==(4,4,4,0) for t,c in p['types']) and n>0 and not (n>=15 and n%5==0)
idx=[i for i in alive if not (starkill(P[i]) or thm29.thm1(P[i]) or thm29.thm2(P[i]) or prop4(P[i]) or k33(P[i]) or key(P[i]) in dead)]
print("alive",len(alive),"after per-root exclusions",len(idx),flush=True)
def tc(p):
    c=Counter()
    for t,n in tall(p): c[t[:3]]+=n
    return c
TC=[tc(P[i]) for i in idx]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
nr=len(pairs)+1
A=lil_matrix((nr,len(idx)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    A[nr-1,j]=1
b=np.zeros(nr); b[-1]=1
MUB=pickle.load(open('/var/tmp/e934/r38_mub.pkl','rb')) if os.path.exists('/var/tmp/e934/r38_mub.pkl') else {}
def mub(i):
    if ST.get(i)=='killed': return float(MUB[i]) if MUB.get(i) is not None else 0.0
    return float(M1[i])
mu=np.array([mub(i) for i in idx])
def c7ub(p): return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
def R(c): return sum(n*(6-t[1])*(t[0]-3) for t,n in c.items())
_CC={}
def cb(k,w):
    if (k,w) not in _CC:
        vals=[sum(comb(f,2) for f in fv) for fv in itertools.product(range(1,4),repeat=k) if sum(fv)==w]; _CC[(k,w)]=(min(vals),max(vals))
    return _CC[(k,w)]
def csum(p,wh): return sum(c*cb(t[0],t[2])[wh] for t,c in tall(p))
rows=[]; names=[]
rows.append([4*c7ub(P[i])-R(c) for i,c in zip(idx,TC)]); names.append('7LP')            # >= 0
rows.append([4*(P[i]['cp2']+3*P[i]['cp3'])-csum(P[i],0) for i in idx]); names.append('6fwd')
rows.append([csum(P[i],1)+3*comb(P[i]['e'],2)+comb(P[i]['cp2']+P[i]['cp3'],2)+comb(P[i]['cp3'],2)-4*(P[i]['cp2']+3*P[i]['cp3']) for i in idx]); names.append('6rev')
NEW='--old' not in sys.argv
if NEW:
    rows.append([6*P[i]['e']-(R(c) if P[i]['e']==0 else 0) for i,c in zip(idx,TC)]); names.append('3Bagg')
    for mp in range(1,6):
        rows.append([6*sum(n for t,n in c.items() if t[1]==mp)-(sum(n*(6-t[0]) for t,n in c.items() if t[1]==6-mp) if P[i]['e']==0 else 0) for i,c in zip(idx,TC)]); names.append('S3agg_m%d'%mp)

# ---------------- Round 38 PAIR LP (Peter/Cleveland edge-charge idea), neighbour label lab(q) = (c6(q), e(q)) -------------
# y[p,L] = number of ordered edges (v,u) with profile(v)=p and lab(u)=L, per root (normalised by n).  Per-root facts:
#  (b) sum_L y[p,L] = 6 pi_p
#  (c) 6-loc (Thm 3A): sum_L c6(L) y[p,L] = (2 c6(p) + X) pi_p with Xlo(p) <= X <= Xhi(p)
#  (d) Thm 3B at e(p) = 0: sum_L e(L) y[p,L] = R(p) pi_p
#  (e) edge symmetry: sum_{p: lab(p)=a} y[p,b] = sum_{p: lab(p)=b} y[p,a]
from scipy.sparse import coo_matrix, vstack as svstack, hstack as shstack, csr_matrix
def lab(p): return (p['cp2']+3*p['cp3'],p['e'])
LAB=sorted({lab(P[i]) for i in idx}); LI={L:k for k,L in enumerate(LAB)}; nL=len(LAB); n=len(idx)
print("labels",LAB,flush=True)
def yv(j,L): return n+j*nL+LI[L]
NV=n+n*nL
ri=[];ci=[];vv=[];lo=[];hi=[]; r=[0]
def addrow(ent,l,h):
    for c,v in ent: ri.append(r[0]); ci.append(c); vv.append(v)
    lo.append(l); hi.append(h); r[0]+=1
# duality + normalisation (equalities on pi)
Acsr=A.tocsr()
for rr in range(Acsr.shape[0]):
    st,en=Acsr.indptr[rr],Acsr.indptr[rr+1]
    addrow(list(zip(Acsr.indices[st:en].tolist(),Acsr.data[st:en].tolist())),b[rr],b[rr])
for k in range(len(rows)):   # aggregated rows >= 0
    addrow([(j,float(rows[k][j])) for j in range(n) if rows[k][j]],0,np.inf)
for j,i in enumerate(idx):
    p=P[i]; c6p=p['cp2']+3*p['cp3']
    addrow([(yv(j,L),1.0) for L in LAB]+[(j,-6.0)],0,0)
    Xlo=csum(p,0); Xhi=csum(p,1)+3*comb(p['e'],2)+comb(p['cp2']+p['cp3'],2)+comb(p['cp3'],2)
    ent=[(yv(j,L),float(L[0])) for L in LAB if L[0]]
    addrow(ent+[(j,-(2*c6p+Xlo))],0,np.inf); addrow(ent+[(j,-(2*c6p+Xhi))],-np.inf,0)
    if p['e']==0:
        addrow([(yv(j,L),float(L[1])) for L in LAB if L[1]]+[(j,-float(R(TC[j])))],0,0)
for a in range(nL):
    for bb in range(a+1,nL):
        ent=[(yv(j,LAB[bb]),1.0) for j,i in enumerate(idx) if lab(P[i])==LAB[a]]+[(yv(j,LAB[a]),-1.0) for j,i in enumerate(idx) if lab(P[i])==LAB[bb]]
        addrow(ent,0,0)
M=coo_matrix((vv,(ri,ci)),shape=(r[0],NV)).tocsr(); lo=np.array(lo); hi=np.array(hi)
print("pair LP rows",M.shape,"nnz",M.nnz,flush=True)
from scipy.optimize import milp, LinearConstraint, Bounds
c=np.zeros(NV); c[:n]=-mu
res=linprog(c,A_ub=svstack([M[np.isfinite(hi)],-M[np.isfinite(lo)&~(lo==hi)]]),b_ub=np.concatenate([hi[np.isfinite(hi)&~(lo==hi)] if False else hi[np.isfinite(hi)],-lo[np.isfinite(lo)&~(lo==hi)]]),bounds=(0,None),method='highs') if False else None
eq=(lo==hi); ub_=np.isfinite(hi)&~eq; lb_=np.isfinite(lo)&~eq
res=linprog(c,A_eq=M[eq],b_eq=lo[eq],A_ub=svstack([M[ub_],-M[lb_]]).tocsr(),b_ub=np.concatenate([hi[ub_],-lo[lb_]]),bounds=(0,None),method='highs')
print("status",res.status,res.message,flush=True)
if res.status==0:
    print("PAIR max sum pi Mub = %.4f"%(-res.fun),flush=True)
    x=res.x[:n]; sup=sorted([(x[j],j) for j in range(n) if x[j]>1e-9],reverse=True)
    for w,j in sup[:30]:
        i=idx[j]; p=P[i]; yy={L:round(res.x[yv(j,L)],4) for L in LAB if res.x[yv(j,L)]>1e-9}
        print("  %.4f Mub %.1f st %s"%(w,mu[j],ST.get(i,'s1kill' if M1[i]<0 else 's1')),(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],'R',R(TC[j]),'nbr',yy,flush=True)
    need=[idx[j] for w,j in sup if ST.get(idx[j])=='killed' and idx[j] not in MUB]
    print("REFINE",','.join(map(str,need)),flush=True)
