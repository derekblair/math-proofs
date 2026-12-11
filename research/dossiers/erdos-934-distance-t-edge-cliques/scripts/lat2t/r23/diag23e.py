import pickle,sys
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from g6_stage1 import run, sqlo, Neps
from g6_stage2e import stage2e as stage2d
P3=pickle.load(open('/var/tmp/e934/r21_prof3.pkl','rb')); r=run(3,20,40,P3)
print("k3:",[stage2d(p,x,mg+(lambda lo:lo*lo if lo>0 else 0)(sqlo(x['LB0'])-x['Ebad']-Neps(p,2)),2,2)[0] for p,x,mg in r['surv']])
S=pickle.load(open('/var/tmp/e934/r21_s1surv4.pkl','rb'))
from collections import Counter
c=Counter()
for p,x,mg in S[:40]:
    lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,2); lhs=mg+(lo*lo if lo>0 else 0)
    try: c[stage2d(p,x,lhs,3,2)[0]]+=1
    except TimeoutError: c['timeout']+=1
print("k4 beta0 first 40:",dict(c))
