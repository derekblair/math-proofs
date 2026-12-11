# Round 38: global LP over root-profile multiplicities pi (complete duality-alive list, any margin), with every per-root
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
G=np.array(rows,dtype=float)
res=linprog(-mu,A_ub=-G,b_ub=np.zeros(len(rows)),A_eq=A.tocsr(),b_eq=b,bounds=(0,None),method='highs')
print("status",res.status,res.message,flush=True)
if res.status==0:
    print("rows",names); print("max sum pi Mub = %.4f"%(-res.fun))
    print("row duals",dict(zip(names,np.round(res.ineqlin.marginals,4))))
    sup=sorted([(res.x[j],j) for j in range(len(idx)) if res.x[j]>1e-9],reverse=True)
    for w,j in sup[:30]:
        i=idx[j]; p=P[i]
        print("  %.4f Mub %.1f st %s"%(w,mu[j],ST.get(i,'s1kill' if M1[i]<0 else 's1')),(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],'R',R(TC[j]),flush=True)
    pickle.dump(dict(idx=idx,x=res.x),open('/var/tmp/e934/r38_lp.pkl','wb'))
    need=[idx[j] for w,j in sup if ST.get(idx[j])=='killed' and idx[j] not in MUB]
    print("REFINE",','.join(map(str,need)),flush=True)
if '--multi' in sys.argv:
    for n,s in enumerate(LS,1):
        if len(bysig[s])>1: print("multi line",n,[dict(Lk[k]['E']) for k in bysig[s]])
