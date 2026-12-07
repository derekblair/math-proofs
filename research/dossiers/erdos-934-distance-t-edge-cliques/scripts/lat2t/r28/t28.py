import pickle,sys,time
sys.path.insert(0,'../r21')
from g6_enum import key
import gen28
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L=[p for p in P if key(p) in keep]
Z=dict(pickle.load(open('/var/tmp/e934/r27_zrun.pkl','rb')))
sel=[p for p in L if Z.get(key(p)) in ('feasible','unknown')]
print(len(sel),flush=True)
for p in sel:
    for lp in (True,False):
        t=time.time(); st,c,n=gen28.test_z(p,lp=lp,tl=200); print("lp" if lp else "ip",st,"%.1fs"%(time.time()-t),(p['cp2'],p['e']),p['n111'],p['n222'],p['types'],flush=True)
