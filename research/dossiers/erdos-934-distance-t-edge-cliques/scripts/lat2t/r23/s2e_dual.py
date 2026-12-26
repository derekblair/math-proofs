# Intersect the stage2e survivors and timeouts with the duality-alive profile set (Lemma 24.1).
import pickle,sys,random
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from stage1_beta import run_beta
from g6_enum import key
from collections import Counter
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); K6,N,S=run_beta(4,40,240,15,P); random.Random(2).shuffle(S)
_,out=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb'))
AK=pickle.load(open('/var/tmp/e934/r24_dual_alivekeys.pkl','rb')); AG=pickle.load(open('/var/tmp/e934/r23_agy15.pkl','rb'))
c=Counter(); keep=set()
for i,st in out:
    k=key(S[i][0]); c[(st,k in AK,AG[k][0])]+=1
    if st!='killed' and k in AK: keep.add(k)
for kk,vv in sorted(c.items()): print(kk,vv)
print("stage2e surv+timeout that are duality-alive:",len(keep))
pickle.dump(keep,open('/var/tmp/e934/r24_s2e_alive_keys.pkl','wb'))
