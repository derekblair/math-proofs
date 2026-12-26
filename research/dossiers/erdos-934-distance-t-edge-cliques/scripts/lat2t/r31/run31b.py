import pickle,sys,time
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
from g6_enum import key
import cg31b as cg31
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
KP={key(p):p for p in P}
E=int(sys.argv[1])
sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==0 and KP[k]['e']==E]
print(len(sel),flush=True); out=[]
for p in sel[int(sys.argv[2]) if len(sys.argv)>2 else 0:]:
    t=time.time(); st,a,n=cg31.test(p,extra=42 if E==1 else 0,verbose=('v' in sys.argv)); out.append((key(p),st))
    print(st,n,"%.0fs"%(time.time()-t),p['n222'],p['types'],flush=True)
    pickle.dump(out,open('/var/tmp/e934/r31b_cg_e%d.pkl'%E,'wb'))
