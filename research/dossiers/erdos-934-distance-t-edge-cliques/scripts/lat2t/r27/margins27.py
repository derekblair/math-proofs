# Round 27: pickle the stage-1 (beta = 15) margin M1(p) = lhs - rhs for every k = 4 profile, using run_beta's exact
# formulas (kp=4, a2=40, a3=240, beta=15) with K6 and N computed over all 276472 profiles.
# Output: /var/tmp/e934/r27_M1.pkl = {profile index: Fraction}.
import sys,pickle,time
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from fractions import Fraction as F
from g6_stage1 import evalp, K6of, sqlo, Neps, Xov, X3min
from stage1_beta import Nge4
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
kp,a2,a3,beta=4,40,240,15
fmax=2 if 3*kp<=9 else 3; Cmax=1 if 3*kp<=6 else 2
t=time.time(); ev=[evalp(p,fmax) for p in P]; print("evalp",time.time()-t,flush=True)
K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P); print("K6",K6,"N",N,flush=True)
M={}
for i,(p,x) in enumerate(zip(P,ev)):
    lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,Cmax); rhs=lo*lo if lo>0 else F(0)
    lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
    M[i]=lhs-rhs
pickle.dump(M,open('/var/tmp/e934/r27_M1.pkl','wb'))
print("done",sum(1 for v in M.values() if v>=0),"nonneg of",len(M),time.time()-t)
