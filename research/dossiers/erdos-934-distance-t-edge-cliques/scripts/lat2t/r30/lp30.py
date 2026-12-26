# Round 30: lp28 plus the adjacent-root-pair coupling from agy Theorem 3B (verified 30.1), aggregated by neighbour class.
# A class is c = (cp2, cp3, e). Y[c,c'] is the fraction of ordered edges (v,u) with v in c and u in c', over 6n.
#  (Y1) sum_c' Y[c,c'] = sum_{p in c} pi_p;  (Y2) Y[c,c'] = Y[c',c];
#  (Y3) Theorem 3B.2: at every e(v) = 0 root, sum_{u in N(v)} e(u) = R(v). Summed over roots of class c (e(c) = 0):
#       sum_c' Y[c,c'] e(c') = sum_{p in c} pi_p R(p)/6.
#  (Y4) Theorem 3B.4: at cp = e = 0 roots, sum_u cp_r(u) = #{(x,i): f_x(i) = r} for r = 2, 3. This lies in
#       [lo_r(p), hi_r(p)], taken over f-vectors per type. Summed over class (0,0,0):
#       sum_pi lo_r/6 <= sum_c' Y[(0,0,0),c'] cp_r(c') <= sum_pi hi_r/6.
# Original lp28 header follows.
# Round 28: the global LP with all per-root kills excluded (pi = 0):
#   P1/P2 (Farkas), the (★) corollary (hand proof), zrun IP kills (gen27.test_z), gen28 kills, and r26 gen_run kills if finished.
# Rows: duality (Lemma 24.1), (7-LP), (6-LP), sum pi = 1. Objective: max sum pi Mub, where Mub = M1 (stage 1, beta = 15),
# or 0 for profiles killed by stage2e/stage2f margins. A max < 0 closes 1299.
import pickle,sys,random,os
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27'); sys.path.insert(0,'../r28')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from collections import Counter
from g6_enum import key
sys.path.insert(0,'../r29'); import thm29
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
s2=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb')); s2=s2[1] if isinstance(s2,tuple) else s2
ST={surv1[j]:st for j,st in s2}
if os.path.exists('/var/tmp/e934/r24_s2f15.pkl'):
    s3=pickle.load(open('/var/tmp/e934/r24_s2f15.pkl','rb')); s3=s3[1] if isinstance(s3,tuple) else s3
    for j,st in s3:
        if st=='killed': ST[surv1[j]]='killed'
    print("stage2f merged",flush=True)
dead_keys=set()
for f in ['/var/tmp/e934/r27_zrun.pkl','/var/tmp/e934/r27_zrunB.pkl','/var/tmp/e934/r28_gen28.pkl','/var/tmp/e934/r26_gen.pkl']:
    if os.path.exists(f):
        L=pickle.load(open(f,'rb')); k=[kk for kk,st in L if st=='killed']; dead_keys|=set(k); print(f,"kills",len(k),flush=True)
def tc(p):
    c=Counter({(1,1,1):p['n111'],(2,2,2):p['n222'],(3,3,3):p['n333']})
    for t,n in p['types']: c[t[:3]]+=n
    return c
def c7ub(p): return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
def R(p): return sum(n*(6-t[1])*(t[0]-3) for t,n in tc(p).items())
def starkill(p):
    n=p['n222']
    return p['cp2']==p['cp3']==p['e']==0 and p['n111']==0 and all(t==(4,4,4,0) for t,c in p['types']) and n>0 and not (n>=15 and n%5==0)
idx=[i for i in alive if not starkill(P[i]) and not thm29.thm1(P[i]) and not thm29.thm2(P[i]) and key(P[i]) not in dead_keys]
print("profiles",len(alive),"after per-root exclusions",len(idx),flush=True)
TC=[tc(P[i]) for i in idx]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
A=lil_matrix((len(pairs)+1,len(idx)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    A[len(pairs),j]=1
b=np.zeros(len(pairs)+1); b[-1]=1
mu=np.array([0.0 if ST.get(i)=='killed' else float(M1[i]) for i in idx])
g7=np.array([4*c7ub(P[i])-R(P[i]) for i in idx],dtype=float)
g6=np.array([4*(P[i]['cp2']+3*P[i]['cp3'])-sum(n*(t[2]-t[0]) for t,n in P[i]['types']) for i in idx],dtype=float)
import itertools
from math import comb
_CC={}
def cbounds(k,w):
    if (k,w) not in _CC:
        vals=[sum(comb(f,2) for f in fv) for fv in itertools.product(range(1,4),repeat=k) if sum(fv)==w]
        _CC[(k,w)]=(min(vals),max(vals))
    return _CC[(k,w)]
def csum(p,which):
    T=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    return sum(c*cbounds(t[0],t[2])[which] for t,c in T if c)
# (6-eq) [agy Theorem 3A, verified 29.3]: 4 sum c6 = sum_v [sum_{x,i} C(f_x(i),2) + P2same + Q2], with
#   0 <= P2same <= 3 C(e,2) and 0 <= Q2 <= C(cp2+cp3,2) + C(cp3,2).
g6=np.array([4*(P[i]['cp2']+3*P[i]['cp3'])-csum(P[i],0) for i in idx],dtype=float)     # forward, sharpened
g6r=np.array([csum(P[i],1)+3*comb(P[i]['e'],2)+comb(P[i]['cp2']+P[i]['cp3'],2)+comb(P[i]['cp3'],2)-4*(P[i]['cp2']+3*P[i]['cp3']) for i in idx],dtype=float)
from scipy.sparse import hstack as sh, vstack as sv, csr_matrix, lil_matrix as LM
cls=sorted({(P[i]['cp2'],P[i]['cp3'],P[i]['e']) for i in idx}); C=len(cls); ci={c:t for t,c in enumerate(cls)}
NY=C*C; Yi=lambda a,b: a*C+b
def frange(p,r):
    T=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    lo=hi=0
    for t,c in T:
        if not c: continue
        vals=[sum(1 for f in fv if f==r) for fv in itertools.product(range(1,4),repeat=t[0]) if sum(fv)==t[2]]
        lo+=c*min(vals); hi+=c*max(vals)
    return lo,hi
pc=[ci[(P[i]['cp2'],P[i]['cp3'],P[i]['e'])] for i in idx]
Rv=[R(P[i]) for i in idx]
rows_eq=[];rows_ub=[];beq2=[];bub2=[]
for a in range(C):
    r=LM((1,len(idx)+NY))
    for j in range(len(idx)):
        if pc[j]==a: r[0,j]=-1
    for bb in range(C): r[0,len(idx)+Yi(a,bb)]=1
    rows_eq.append(r.tocsr()); beq2.append(0)
    for bb in range(a+1,C):
        r=LM((1,len(idx)+NY)); r[0,len(idx)+Yi(a,bb)]=1; r[0,len(idx)+Yi(bb,a)]=-1; rows_eq.append(r.tocsr()); beq2.append(0)
    if cls[a][2]==0:
        r=LM((1,len(idx)+NY))
        for j in range(len(idx)):
            if pc[j]==a and Rv[j]: r[0,j]=-Rv[j]/6
        for bb in range(C):
            if cls[bb][2]: r[0,len(idx)+Yi(a,bb)]=cls[bb][2]
        rows_eq.append(r.tocsr()); beq2.append(0)
if (0,0,0) in ci:
    a=ci[(0,0,0)]
    for rr,pos in [(2,0),(3,1)]:
        rlo=LM((1,len(idx)+NY)); rhi=LM((1,len(idx)+NY))
        for j in range(len(idx)):
            if pc[j]==a:
                lo,hi=frange(P[idx[j]],rr)
                if lo: rlo[0,j]=lo/6
                if hi: rhi[0,j]=-hi/6
        for bb in range(C):
            v=cls[bb][pos]
            if v: rlo[0,len(idx)+Yi(a,bb)]=-v; rhi[0,len(idx)+Yi(a,bb)]=v
        rows_ub+= [rlo.tocsr(),rhi.tocsr()]; bub2+=[0,0]
Aeq=sv([sh([A.tocsr(),csr_matrix((A.shape[0],NY))])]+rows_eq).tocsr(); beqf=np.concatenate([b,beq2])
G=-np.vstack([g7,g6,g6r]); Aub=sv([sh([csr_matrix(G),csr_matrix((3,NY))])]+rows_ub).tocsr(); bubf=np.concatenate([[0,0,0],bub2])
print("classes",cls,flush=True)
res=linprog(-np.concatenate([mu,np.zeros(NY)]),A_ub=Aub,b_ub=bubf,A_eq=Aeq,b_eq=beqf,bounds=(0,None),method='highs')
print("status",res.status,res.message)
if res.status==0:
    print("max sum pi Mub = %.4f"%(-res.fun)); Y=res.x[len(idx):].reshape(C,C); print('Y nonzero',[(cls[a],cls[bb],round(Y[a,bb],4)) for a in range(C) for bb in range(C) if Y[a,bb]>1e-6])
    sup=sorted([(res.x[j],j) for j in range(len(idx)) if res.x[j]>1e-9],reverse=True)
    for w,j in sup[:40]:
        i=idx[j]; p=P[i]
        if '--keys' in sys.argv: print("KEY",repr(key(p)))
        print("  %.4f Mub %.1f g7 %d g6 %d st %s"%(w,mu[j],g7[j],g6[j],ST.get(i,'s1kill')),(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'])
