import pickle,time,random
from fractions import Fraction as F
from g6_stage1 import run, sqlo, Neps
from g6_stage2 import stage2
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
r=run(4,40,240,P); S=r['surv']; random.Random(1).shuffle(S)
pickle.dump(S,open('/var/tmp/e934/r21_s1surv4.pkl','wb'))
from collections import Counter
print(Counter((p['cp2'],p['cp3'],p['e']) for p,x,m in S)); print(Counter(p['n222']+sum(n for t,n in p['types'] if t[0]==2) for p,x,m in S))
for p,x,mg in S[:6]:
    t=time.time(); lhs=mg+(lambda lo:(lo*lo if lo>0 else 0))(sqlo(x['LB0'])-x['Ebad']-Neps(p,2))
    print(stage2(p,x,lhs,3,2), "%.1fs"%(time.time()-t), flush=True)
