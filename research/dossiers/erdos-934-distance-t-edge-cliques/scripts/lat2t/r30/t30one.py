import pickle,sys,time
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
from g6_enum import key
import gen30, itertools
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
KP={key(p):p for p in P}
sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
p=sel[int(sys.argv[1])]; print(p['n222'],p['types'],flush=True)
t=time.time()
var,A,lo,hi,ub=gen30.build(p,None,())
print("vars",len(var),"rows",len(lo),"%.0fs"%(time.time()-t),flush=True)
