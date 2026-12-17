import pickle,sys,time
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r26')
from g6_enum import key
import gen27
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L=[p for p in P if key(p) in keep]
core=[p for p in L if p['cp2']==1 and p['n222']==1 and p['e']==0 and {t[:3] for t,n in p['types']}<= {(3,3,4),(4,3,4),(3,4,4),(4,4,4)}]
print("P3/P4 candidates",len(core),flush=True)
for p in core:
    t=time.time(); st,c,n=gen27.test(p,lp=('lp' in sys.argv))
    print(st,n,"%.0fs"%(time.time()-t),p['types'],p['n333'],{k:v for k,v in p['E'].items() if v},c,flush=True)
