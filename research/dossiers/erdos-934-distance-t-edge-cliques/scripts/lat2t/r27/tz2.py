# Cross-check: gen27.test (V2 placements enumerated up to S6) against gen27.test_z (V2 placement as binary variables).
import pickle,sys,time,random
sys.path.insert(0,'../r21')
from g6_enum import key
import gen27
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L=[p for p in P if key(p) in keep]
sel=[p for p in L if p['cp2']==1 and p['n222']==1 and p['e']==0 and {t[:3] for t,n in p['types']}<= {(3,3,4),(4,3,4),(3,4,4),(4,4,4)}]
small=[p for p in L if p['n222']+sum(c for t,c in p['types'] if t[0]==2)<=4]; random.Random(5).shuffle(small)
sel+=small[:10]
P0=[p for p in P if p['cp2']==p['cp3']==p['e']==0 and p['n222']==10 and p['types']==(((2,4,4,0),1),((4,4,4,0),21))]
sel+=P0
for p in sel:
    t=time.time(); a=gen27.test_z(p,lp=False,tl=120)[0]; t1=time.time()-t
    b=gen27.test(p,lp=False,tl=120)[0]; t2=time.time()-t-t1
    print("z:",a,"%.1fs"%t1,"enum:",b,"%.1fs"%t2,"AGREE" if a==b else "DISAGREE",p['cp2'],p['e'],p['n222'],p['types'],flush=True)
