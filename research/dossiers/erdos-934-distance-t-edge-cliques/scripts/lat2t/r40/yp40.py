# Round 40 fix of cg39 local(): a profile is a per-root pair kill ONLY on linprog status 2 (infeasible), and then only
# with an exact rational Farkas ray, re-checked by verify_yp40.py (fractions only). Other non-optimal statuses are UNRESOLVED.
# Y_p (per root, labels L over a label set):  sum_L y_L = 6;  2c6+Xlo <= sum c6(L) y_L <= 2c6+Xhi;
#   e(p)=0:  sum e(L) y_L = R(p);  sum n4(L) y_L >= D4(p);  sum n1(L) y_L >= D1(p);  y >= 0.
# Farkas: (lam_eq free, mu_ub >= 0) with  A_eq^T lam + A_ub^T mu >= 0 on every label column  and  b.lam + b_ub.mu < 0.
import sys, os, json, pickle, numpy as np
from fractions import Fraction as Fr
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','r38'))
src=open('cg39.py').read(); src=src[:src.index("# per-root emptiness check of Y_p")]
exec(src)
from scipy.optimize import linprog
from collections import Counter
# label set over the FULL roster (all 276,472 enumerated profiles, no exclusions) -- strongest form
def tcf(p):
    c=Counter()
    for t,nn in tall(p): c[t[:3]]+=nn
    return c
FULL=set()
for p in P:
    c=tcf(p); FULL.add((p['cp2']+3*p['cp3'],p['e'],sum(v for t,v in c.items() if t[1]==4),sum(v for t,v in c.items() if t[1]==1)))
FULL=sorted(FULL); print("labels: alive-list",nL,"full roster",len(FULL),flush=True)
def system(j,labs):
    c6l=np.array([L[0] for L in labs]); el=np.array([L[1] for L in labs]); n4l=np.array([L[2] for L in labs]); n1l=np.array([L[3] for L in labs])
    Aeq=[np.ones(len(labs))]; beq=[6]; Aub=[c6l,-c6l]; bub=[2*int(c6[j])+int(Xhi[j]),-(2*int(c6[j])+int(Xlo[j]))]
    if ee[j]==0:
        Aeq.append(el); beq.append(int(Rv[j])); Aub.append(-n4l); bub.append(-int(D4[j])); Aub.append(-n1l); bub.append(-int(D1[j]))
    return np.array(Aeq,float),np.array(beq,float),np.array(Aub,float),np.array(bub,float)
def farkas(Ae,be,Au,bu):
    ne,nu=len(be),len(bu)
    # variables (lam+, lam-, mu) >= 0; constraints  -(Ae^T lam + Au^T mu) <= 0;  -(b.lam + bu.mu) <= 1; min b.lam+bu.mu
    M=np.hstack([Ae.T,-Ae.T,Au.T]); cvec=np.concatenate([be,-be,bu])
    r=linprog(cvec,A_ub=np.vstack([-M,-cvec[None,:]]),b_ub=np.concatenate([np.zeros(M.shape[0]),[1]]),bounds=(0,None),method='highs')
    if r.status!=0 or r.fun>-1e-9: return None
    z=r.x; lam=z[:ne]-z[ne:2*ne]; mu=z[2*ne:]
    for den in (10,100,1000,10**4,10**6):
        L=[Fr(float(v)).limit_denominator(den) for v in lam]; U=[max(Fr(0),Fr(float(v)).limit_denominator(den)) for v in mu]
        okc=all(sum(L[a]*Fr(int(Ae[a,k])) for a in range(ne))+sum(U[a]*Fr(int(Au[a,k])) for a in range(nu))>=0 for k in range(Ae.shape[1]))
        if okc and sum(L[a]*int(be[a]) for a in range(ne))+sum(U[a]*int(bu[a]) for a in range(nu))<0: return [str(x) for x in L],[str(x) for x in U]
    return None
res={'kills':[],'unresolved':[],'status_counts':{}}
LS_alive=[tuple(int(x) for x in L) if not (isinstance(L,tuple) and L and L[0]=='P') else L for L in LSET]
for g,js in groups.items():
    j=js[0]
    Ae,be,Au,bu=system(j,LS_alive)
    r=linprog(np.zeros(Ae.shape[1]),A_eq=Ae,b_eq=be,A_ub=Au,b_ub=bu,bounds=(0,None),method='highs')
    res['status_counts'][r.status]=res['status_counts'].get(r.status,0)+1
    if r.status==0: continue
    ids=[int(idx[k]) for k in js]
    if r.status!=2: res['unresolved'].append(dict(ids=ids,status=int(r.status))); continue
    # status 2: Farkas over the FULL roster label set first, then the alive-list label set
    for nm,labs in (('full',FULL),('alive',LS_alive)):
        Ae2,be2,Au2,bu2=system(j,labs); f=farkas(Ae2,be2,Au2,bu2)
        if f: res['kills'].append(dict(ids=ids,labelset=nm,lam=f[0],mu=f[1])); break
    else: res['unresolved'].append(dict(ids=ids,status=2,note='no exact Farkas ray found'))
print("local LP status counts",res['status_counts'],flush=True)
print("kills",[(k['ids'],k['labelset']) for k in res['kills']],"unresolved",res['unresolved'],flush=True)
json.dump(res,open('/var/tmp/e934/r40_yp_kills.json','w'))
