# Round 37: re-run the 5 MARGIN-only kills (stage2f, beta = 15) with exactness assertions: every quantity entering the
# kill decision (lhs, LB0, resid, other, Neps, theta) must be an int or Fraction (no float anywhere).
import pickle,sys,json,time
from fractions import Fraction as F
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r23')
from g6_enum import key
from stage1_beta import run_beta
import g6_stage2f as S2
from g6_stage1 import Neps
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
mk=set(k for k,v in V.items() if v==['MARGIN'])
K6,N,SS=run_beta(4,40,240,15,P)
tgt=[(p,x,lhs) for p,x,lhs in SS if key(p) in mk]
print("found",len(tgt),"of",len(mk),flush=True)
ex=lambda v: isinstance(v,(int,F)) and not isinstance(v,bool)
for p,x,lhs in tgt:
    s=S2.setup(p,3)
    vals=dict(lhs=lhs,LB0=x['LB0'],resid=s['resid'],other=s['other'],Neps=Neps(p,2))
    bad=[k for k,v in vals.items() if not ex(v)]
    t0=time.time(); st,info=S2.stage2f(p,x,lhs,3,2,node_cap=10**8,beta=15)
    print(st,info,'nonexact:',bad,'lhs=%s'%lhs,'%.0fs'%(time.time()-t0),(p['cp2'],p['cp3'],p['e']),p['n222'],p['types'],flush=True)
