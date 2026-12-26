import pickle,sys,time,json
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
from g6_enum import key
import gen30
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
res=[k for k,v in V.items() if not v]
KP={key(p):p for p in P}
sel=[KP[k] for k in res if KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
print(len(sel),flush=True); out=[]
for p in sel:
    t=time.time(); st,c,n=gen30.test_z(p,lp=('lp' in sys.argv),tl=300); out.append((key(p),st))
    print(st,"%.0fs"%(time.time()-t),p['n222'],p['types'],flush=True)
    pickle.dump(out,open('/var/tmp/e934/r30_gen30%s.pkl'%('lp' if 'lp' in sys.argv else ''),'wb'))
