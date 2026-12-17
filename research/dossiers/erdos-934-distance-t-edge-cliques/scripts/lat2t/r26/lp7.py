# Round 26: global LP combining type duality (Lemma 24.1) with the 7-cycle inequality (7-LP), over all duality-alive
# k = 4 profiles. (7-LP): sum_v [4 c7(v) - R(v)] >= 0, where
#   c7(v) = sum over lateral N3 edges of p(y) p(y') <= e + lam2 + lam2/2 when cp3 = 0, and <= 9e otherwise;
#   R(v) = sum_{x in N4} (6 - m_x)(k_x - 3).
# Every k = 4 profile has |N5| = 0 (|N3| + |N4| = 396 is forced).
import pickle,sys
sys.path.insert(0,'../r21')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from collections import Counter
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
def tc(p):
    c=Counter({(1,1,1):p['n111'],(2,2,2):p['n222'],(3,3,3):p['n333']})
    for t,n in p['types']: c[t[:3]]+=n
    return c
def c7ub(p):
    return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
def R(p): return sum(n*(6-t[1])*(t[0]-3) for t,n in tc(p).items())
TC=[tc(P[i]) for i in alive]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
A=lil_matrix((len(pairs)+1,len(alive)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    A[len(pairs),j]=1
b=np.zeros(len(pairs)+1); b[-1]=1
g=np.array([4*c7ub(P[i])-R(P[i]) for i in alive],dtype=float)
print("profiles",len(alive),"with 4c7-R >= 0:",int((g>=0).sum()),"max",g.max(),"min",g.min(),flush=True)
# maximise sum pi g subject to the balance constraints; if the max is < 0, (7-LP) plus duality is infeasible
res=linprog(-g,A_eq=A.tocsr(),b_eq=b,bounds=(0,None),method='highs')
print("status",res.status,"max sum pi(4c7-R) =",-res.fun if res.status==0 else None)
if res.status==0:
    sup=[(res.x[j],alive[j]) for j in range(len(alive)) if res.x[j]>1e-9]
    for wgt,i in sorted(sup,reverse=True)[:6]:
        p=P[i]; print("  %.4f"%wgt,(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],"g",4*c7ub(p)-R(p))
