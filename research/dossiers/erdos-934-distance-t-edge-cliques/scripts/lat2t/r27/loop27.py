# Round 27: column-generation loop. Solve the lp27 LP (duality + (7-LP) + (6-LP) 4 sum c6 >= sum Xov + summed margin;
# profiles killed per root by (★) or the exact P1/P2 program are excluded), take the optimal support,
# test each support profile with the per-root relaxation gen27 (LP mode: LP-infeasible means IP-infeasible, so the kill
# is sound at every root), drop the killed ones (pi = 0), and repeat. Stop when max sum pi Mub < 0 (closure) or when
# the support survives gen27.
import pickle,sys,random,time,signal
sys.path.insert(0,'../r21')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
from collections import Counter
from fractions import Fraction as F
from multiprocessing import Pool
import gen27
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); alive=pickle.load(open('/var/tmp/e934/r24_dual_alive.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
s2=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb')); s2=s2[1] if isinstance(s2,tuple) else s2
ST={surv1[j]:st for j,st in s2}
def tc(p):
    c=Counter({(1,1,1):p['n111'],(2,2,2):p['n222'],(3,3,3):p['n333']})
    for t,n in p['types']: c[t[:3]]+=n
    return c
def c7ub(p): return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
def R(p): return sum(n*(6-t[1])*(t[0]-3) for t,n in tc(p).items())
def starkill(p):
    # Corollary of (★), verified in 27.x: at a root with cp = e = 0, n111 = 0 and all non-free types (4,4,4),
    # every y adjacent to a (2,2,2) vertex has five (2,2,2) neighbours. So n222 = 5q/2 with q >= 6, i.e. n222 is 0 or in {15, 20, ...}.
    n=p['n222']
    return p['cp2']==p['cp3']==p['e']==0 and p['n111']==0 and all(t==(4,4,4,0) for t,c in p['types']) and n>0 and not (n>=15 and n%5==0)
def isP12(p):
    E=p['E']; return p['cp2']==p['cp3']==p['e']==0 and ((p['n222'],p['n333'],E.get((3,3)),E.get((3,4)),E.get((2,4)))in[(6,222,327,12,24),(7,220,325,10,28)]) and all(t[:3]==(4,4,4) for t,n in p['types'])
idx=[i for i in alive if not isP12(P[i]) and not starkill(P[i])]
print('excluded by P1/P2 or (★):',len(alive)-len(idx),flush=True)
TC=[tc(P[i]) for i in idx]
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TC for t in c if t[0]!=t[1]})
A=lil_matrix((len(pairs)+1,len(idx)))
for j,c in enumerate(TC):
    for r,(t,u) in enumerate(pairs):
        v=c.get(t,0)-c.get(u,0)
        if v: A[r,j]=v
    A[len(pairs),j]=1
A=A.tocsc(); b=np.zeros(len(pairs)+1); b[-1]=1
mu=np.array([0.0 if ST.get(i)=='killed' else float(M1[i]) for i in idx]); g=np.array([4*c7ub(P[i])-R(P[i]) for i in idx],dtype=float)
g6=np.array([4*(P[i]['cp2']+3*P[i]['cp3'])-sum(n*(t[2]-t[0]) for t,n in P[i]['types']) for i in idx],dtype=float)
GU=-np.vstack([g,g6])
def job(i):
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL)
    try: st,c,n=gen27.test(P[i],lp=True,tl=TL)
    except TimeoutError: st,c,n='timeout',None,0
    signal.alarm(0); return i,st
TL=int(sys.argv[2]) if len(sys.argv)>2 else 300
dead=set(); status={}
try: dead,status=pickle.load(open('/var/tmp/e934/r27_loop.pkl','rb'))
except Exception: pass
it=0
with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 2) as pool:
    while True:
        it+=1
        ub=np.array([0.0 if idx[j] in dead else np.inf for j in range(len(idx))])
        res=linprog(-mu,A_ub=GU,b_ub=[0.0,0.0],A_eq=A,b_eq=b,bounds=list(zip([0]*len(idx),ub)),method='highs')
        if res.status!=0: print("it",it,"LP status",res.status,res.message,flush=True); break
        val=-res.fun; sup=[idx[j] for j in range(len(idx)) if res.x[j]>1e-9]
        print("it",it,"max sum pi Mub = %.4f"%val,"support",len(sup),"dead",len(dead),time.strftime('%H:%M:%S'),flush=True)
        if val<0: print("CLOSED: max < 0",flush=True); break
        todo=[i for i in sup if i not in status]
        if not todo: print("support all survive gen27:",[(i,status[i]) for i in sup],flush=True); break
        for i,st in pool.imap_unordered(job,todo):
            status[i]=st
            if st=='killed': dead.add(i)
            p=P[i]; print("   gen27",st,(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],"Mub %.1f"%mu[idx.index(i)],flush=True)
        pickle.dump((dead,status),open('/var/tmp/e934/r27_loop.pkl','wb'))
