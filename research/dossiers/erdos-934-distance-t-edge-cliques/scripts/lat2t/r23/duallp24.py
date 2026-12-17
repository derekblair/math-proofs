# Weakest LP form of type duality (round 24 prototype).
# Find pi >= 0 on duality-alive profiles with sum_p pi_p (n_t(p) - n_t*(p)) = 0 for all t, and mass 1 on the "surviving" set.
# Margins of killed profiles are taken as 0, which is an upper bound and therefore valid but weak.
# Surviving set = agy beta=15 survivors (a proxy until stage2f is final).
import pickle,sys
sys.path.insert(0,'../r21')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from collections import Counter
from g6_enum import key
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
AG=pickle.load(open('/var/tmp/e934/r23_agy15.pkl','rb'))
survset=set(k for k,(s,m) in AG.items() if s=='surv') if len(sys.argv)<2 else pickle.load(open(sys.argv[1],'rb'))
def tc(p):
    c=Counter({(1,1,1):p['n111'],(2,2,2):p['n222'],(3,3,3):p['n333']})
    for t,n in p['types']: c[t[:3]]+=n
    return c
TC=[tc(P[i]) for i in alive]; isS=[key(P[i]) in survset for i in alive]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
A=lil_matrix((len(pairs)+1,len(alive)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    if isS[j]: A[len(pairs),j]=1
b=np.zeros(len(pairs)+1); b[-1]=1
print("vars",len(alive),"surv-vars",sum(isS),"constraints",len(pairs)+1,flush=True)
res=linprog(np.zeros(len(alive)),A_eq=A.tocsr(),b_eq=b,bounds=(0,None),method='highs')
print("status",res.status,res.message)
if res.status==0:
    x=res.x; sup=[(x[j],alive[j],isS[j]) for j in range(len(alive)) if x[j]>1e-9]
    print("support",len(sup),"surv in support",sum(1 for s in sup if s[2]))
