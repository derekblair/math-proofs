import pickle,sys
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from g6_stage1 import sqlo, Neps
from g6_stage2c import stage2c
from collections import Counter
S=pickle.load(open('/var/tmp/e934/r21_s1surv4.pkl','rb')); c=Counter()
for p,x,mg in S[:40]:
    lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,2); lhs=mg+(lo*lo if lo>0 else 0)
    try: c[stage2c(p,x,lhs,3,2)[0]]+=1
    except TimeoutError: c['timeout']+=1
print("2c first40",dict(c))
