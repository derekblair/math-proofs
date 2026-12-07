# Round 27: the global profile-frequency LP. pi is the fraction of roots with each duality-alive k = 4 profile.
#   (D)  type duality (Lemma 24.1): sum_p pi_p (n_t(p) - n_{t*}(p)) = 0 for every type pair t != t*.
#   (7)  (7-LP), proved in 26.4: sum_p pi_p (4 c7ub(p) - R(p)) >= 0.
#   (M)  summed Minkowski inequality: sum_p pi_p Mub(p) >= 0, where
#          Mub = M1 (the exact stage-1 beta=15 margin) for stage-1 kills, stage-2 survivors and stage-2 timeouts,
#          Mub = 0 for stage-2(e) kills (their true margin is < 0, and M1 >= 0 for them).
#   (X)  P1 and P2 are excluded (exact per-root kill, round 26).
# We maximise sum pi Mub subject to (D), (7), sum pi = 1. If the maximum is < 0, |E| = 1299 at girth 6 is impossible.
import pickle,sys,random
sys.path.insert(0,'../r21')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from collections import Counter
from fractions import Fraction as F
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
use7=('no7' not in sys.argv)
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
s2=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb')); s2=s2[1] if isinstance(s2,tuple) else s2
ST={surv1[j]:st for j,st in s2}
print("stage1 survivors",len(surv1),"stage2e statuses",Counter(ST.values()),flush=True)
def tc(p):
    c=Counter({(1,1,1):p['n111'],(2,2,2):p['n222'],(3,3,3):p['n333']})
    for t,n in p['types']: c[t[:3]]+=n
    return c
def c7ub(p): return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
def R(p): return sum(n*(6-t[1])*(t[0]-3) for t,n in tc(p).items())
def isP12(p):
    E=p['E']; return p['cp2']==p['cp3']==p['e']==0 and ((p['n222'],p['n333'],E.get((3,3)),E.get((3,4)),E.get((2,4)))in[(6,222,327,12,24),(7,220,325,10,28)]) and all(t[:3]==(4,4,4) for t,n in p['types'])
def Mub(i):
    if ST.get(i)=='killed': return F(0)
    return M1[i]
idx=[i for i in alive if not isP12(P[i])]
print("excluded P1/P2:",len(alive)-len(idx),flush=True)
TC=[tc(P[i]) for i in idx]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
A=lil_matrix((len(pairs)+1,len(idx)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    A[len(pairs),j]=1
b=np.zeros(len(pairs)+1); b[-1]=1
mu=np.array([float(Mub(i)) for i in idx]); g=np.array([4*c7ub(P[i])-R(P[i]) for i in idx],dtype=float)
print("Mub>=0:",int((mu>=0).sum()),"both Mub>=0 and g>=0:",int(((mu>=0)&(g>=0)).sum()),flush=True)
kw=dict(A_ub=-g.reshape(1,-1),b_ub=[0.0]) if use7 else {}
res=linprog(-mu,A_eq=A.tocsr(),b_eq=b,bounds=(0,None),method='highs',**kw)
print("use7",use7,"status",res.status,res.message)
if res.status==0:
    print("max sum pi Mub = %.6f"%(-res.fun))
    sup=sorted([(res.x[j],j) for j in range(len(idx)) if res.x[j]>1e-9],reverse=True)
    print("support",len(sup))
    for wgt,j in sup[:12]:
        i=idx[j]; p=P[i]; print("  %.4f Mub %.2f g %d st %s"%(wgt,mu[j],g[j],ST.get(i,'s1kill')),(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['n333'],p['types'])
    pickle.dump((idx,res.x,res.ineqlin.marginals if use7 else None,res.eqlin.marginals),open('/var/tmp/e934/r27_lp.pkl','wb'))
